#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint64_t;
using Wide = __uint128_t;
using SignedWide = __int128_t;
constexpr int width = 18;

U product_mod(U a, U b, U mod) { return Wide(a) * b % mod; }

U power_mod(U a, U k, U mod) {
    U value=1;
    while (k) {
        if (k & 1) value=product_mod(value,a,mod);
        a=product_mod(a,a,mod);
        k >>= 1;
    }
    return value;
}

bool prime(U n) {
    if (n<2) return false;
    for (U p : {2,3,5,7,11,13,17,19,23,29,31,37}) {
        if (n%p==0) return n==p;
    }
    int s=std::countr_zero(n-1);
    U m=(n-1)>>s;
    for (U a : {2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}) {
        if (a%n==0) continue;
        U y=power_mod(a%n,m,n);
        if (y==1 || y==n-1) continue;
        bool pass=false;
        for (int i=1;i<s;i++) {
            y=product_mod(y,y,n);
            if (y==n-1) { pass=true; break; }
        }
        if (!pass) return false;
    }
    return true;
}

// All endpoints are below 2^63-36. The polynomial step and the doubled endpoint fit in U.
U rho(U n) {
    if (!(n&1)) return 2;
    for (U c=1;;c++) {
        auto step=[&](U a){ return (product_mod(a,a,n)+c)%n; };
        U y=2,x=0,ys=0,d=1,run=1;
        while (d==1 && run<1048576) {
            x=y;
            for (U j=0;j<run;j++) y=step(y);
            for (U k=0;k<run && d==1;k+=64) {
                U q=1; ys=y;
                for (U j=0;j<std::min<U>(64,run-k);j++) {
                    y=step(y);
                    q=product_mod(q,x>y?x-y:y-x,n);
                }
                d=std::gcd(q,n);
            }
            run*=2;
        }
        if (d==n) {
            do { ys=step(ys); d=std::gcd(x>ys?x-ys:ys-x,n); } while (d==1);
        }
        if (1<d && d<n) return d;
    }
}

int valuation(U n, U p) {
    int count=0;
    while (n%p==0) { n/=p; count++; }
    return count;
}

int carries(U n,U p) {
    int carry=0,count=0;
    while (n) {
        U digit=n%p;
        carry=(2*digit+carry>=p);
        count+=carry;
        n/=p;
    }
    return count;
}

const std::vector<U> small=[]{
    std::vector<U> out;
    for (int j=2;j<=997;j++) {
        bool ok=true;
        for (U p:out) { if (p*p>U(j)) break; if (j%p==0) {ok=false;break;} }
        if(ok) out.push_back(j);
    }
    return out;
}();

U factor_failure(U m,U n) {
    if (n==1) return 0;
    if (prime(n)) return valuation(m,n)>carries(m,n)?n:0;
    U d=rho(n);
    U p=factor_failure(m,d);
    return p?p:factor_failure(m,n/d);
}

U large_failure(U m) {
    U n=m;
    for (U p:small) {
        if (p*p>n) break;
        if (n%p) continue;
        int v=0;
        do {n/=p;v++;} while(n%p==0);
        if(p>34 && v>carries(m,p)) return p;
    }
    if (n<=34) return 0;
    // Any unstripped residual <= 997 is prime.
    if (n<=997) return valuation(m,n)>carries(m,n)?n:0;
    return factor_failure(m,n);
}

U small_failure(U n) {
    for (U p:small) {
        if(p>34) break;
        int demand=0;
        for (int i=0;i<width;i++) demand+=valuation(n-i,p);
        if(demand>carries(n,p)) return p;
    }
    return 0;
}

struct Counts { U parameters=0,windows=0,term_tests=0,medium_pass=0,hits=0; };
std::array<uint32_t,35> masks() {
    std::array<uint32_t,35> out{};
    for(int t=-17;t<=17;t++) for(int h=0;h<width;h++)
        if(h-17<=t && t<=h) out[t+17] |= 1u<<h;
    return out;
}

void scan(U base,Counts& s,std::ostream& hits,std::ostream* cert) {
    static const auto covered=masks();
    std::array<U,width> obstruction{};
    uint32_t active=(1u<<width)-1;
    s.parameters++; s.windows+=width;
    std::array<bool,35> seen{};
    while(active) {
        int best=-1,score=0;
        for(int t=0;t<35;t++) {
            if(seen[t]) continue;
            int v=std::popcount(active & covered[t]);
            if(v>score || (v==score && best>=0 && std::abs(t-17)<std::abs(best-17))) {best=t;score=v;}
        }
        if(!score) break;
        seen[best]=true;
        U m=base+best-17;
        s.term_tests++;
        U p=large_failure(m);
        if(p) {
            uint32_t invalid=active & covered[best];
            while(invalid) {
                int h=std::countr_zero(invalid);
                obstruction[h]=p;
                invalid&=invalid-1;
            }
            active &= ~covered[best];
        }
    }
    for(int h=0;h<width;h++) if(active&(1u<<h)) {
        s.medium_pass++;
        U p=small_failure(base+h);
        obstruction[h]=p;
        if(!p) {s.hits++; hits<<base+h<<std::endl;}
    }
    if(cert) {
        cert->write(reinterpret_cast<const char*>(&base),sizeof(base));
        cert->write(reinterpret_cast<const char*>(obstruction.data()),sizeof(U)*width);
    }
}

int main(int argc,char**argv) {
    if(argc==3 && std::string(argv[1])=="gov") {
        U m=std::stoull(argv[2]); std::cout<<large_failure(m)<<" "<<small_failure(m)<<"\n"; return 0;
    }
    if(argc!=9) {std::cerr<<"A B M from to logs-prefix plain/cubic certificate(0/1)\n";return 2;}
    int64_t A=std::stoll(argv[1]),B=std::stoll(argv[2]),M=std::stoll(argv[3]);
    U first=std::stoull(argv[4]),last=std::stoull(argv[5]);
    std::string prefix=argv[6]; bool plain=std::string(argv[7])=="plain";
    bool record=std::string(argv[8])=="1";
    std::ofstream hits(prefix+".hits"),cert;
    if(record) cert.open(prefix+".bin",std::ios::binary);
    Counts s; auto start=std::chrono::steady_clock::now();
    auto report=[&](U x){
        double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::ofstream log(prefix+".json");
        log<<"{\"x\":"<<x<<",\"parameters\":"<<s.parameters<<",\"windows\":"<<s.windows
           <<",\"term_tests\":"<<s.term_tests<<",\"large_prime_survivors\":"<<s.medium_pass
           <<",\"hits\":"<<s.hits<<",\"seconds\":"<<seconds<<"}\n";
    };
    for(U x=first;x<last;x++) {
        SignedWide f=plain?SignedWide(x):SignedWide(x)*x*x-A*SignedWide(x)-B;
        if(f%M) continue;
        f/=M;
        if(f<36 || f>=(SignedWide(1)<<63)-36) throw std::runtime_error("endpoint out of range");
        scan(U(f),s,hits,record?&cert:nullptr);
        if((s.parameters&1023)==0) report(x);
    }
    report(last);
}
