#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using N=uint64_t;
using W=__uint128_t;
using I=__int128_t;
N powm(N a,N e,N n) {
    N r=1;
    while(e) {
        if(e%2) r=(W(r)*a)%n;
        a=(W(a)*a)%n;
        e/=2;
    }
    return r;
}
std::unordered_set<N> proved{2,3};
bool probable(N n) {
    if(n<2) return false;
    if(n%2==0) return n==2;
    N d=n-1; int v=0;
    while(d%2==0) {v++;d/=2;}
    for(N a:{2,3,5,7,11,13,17}) {
        if(a>=n) break;
        N b=powm(a,d,n);
        if(b==1 || b==n-1) continue;
        bool passes=false;
        for(int j=1;j<v;j++) {
            b=W(b)*b%n;
            if(b==n-1) {passes=true;break;}
        }
        if(!passes) return false;
    }
    return true;
}
N split(N n) {
    for(N c=1;;c++) {
        auto f=[&](N x){return N((W(x)*x+c)%n);};
        N x=c,y=c,div=1;
        for(int j=0;j<60000 && div==1;j++) {
            x=f(x); y=f(f(y)); div=std::gcd(x>y?x-y:y-x,n);
        }
        if(div>1 && div<n) return div;
    }
}
bool prove(N p);
void factor_proved(N n,std::vector<N>& factors) {
    for(N q=2;q<=127 && q<=n/q;q+=(q==2?1:2)) {
        while(n%q==0) { factors.push_back(q); n/=q; }
    }
    if(n==1) return;
    if(prove(n)) { factors.push_back(n); return; }
    N a=split(n);
    factor_proved(a,factors); factor_proved(n/a,factors);
}
// Lucas's primality criterion. The probable-prime test is used only for quick rejection.
bool prove(N p) {
    if(proved.contains(p)) return true;
    if(!probable(p)) return false;
    std::vector<N> f;
    factor_proved(p-1,f);
    N remaining=p-1;
    for(N q:f) {
        if(!prove(q) || remaining%q) throw std::runtime_error("factor certificate");
        remaining/=q;
    }
    if(remaining!=1) throw std::runtime_error("incomplete factorization");
    std::sort(f.begin(),f.end()); f.erase(std::unique(f.begin(),f.end()),f.end());
    for(N q:f) {
        bool good=false;
        for(N a=2;a<p && a<1000;a++) {
            if(powm(a,p-1,p)!=1) return false;
            N x=powm(a,(p-1)/q,p);
            if(x>0 && std::gcd(x-1,p)==1) {good=true;break;}
        }
        if(!good) throw std::runtime_error("Lucas witness search exhausted");
    }
    proved.insert(p); return true;
}
bool obstruction(N n,N p) {
    if(!prove(p)) return false;
    // Full interval valuations by factorial quotients, independent from the enumerator's carry logic.
    int demand=0,supply=0;
    for(N q=p;q<=2*n;) {
        demand+=n/q-(n-18)/q;
        supply+=(2*n)/q-2*(n/q);
        if(q>(2*n)/p) break;
        q*=p;
    }
    return demand>supply;
}
int main(int argc,char**argv) {
    if(argc!=8) return 2;
    int64_t A=std::stoll(argv[1]),B=std::stoll(argv[2]),M=std::stoll(argv[3]);
    N begin=std::stoull(argv[4]),end=std::stoull(argv[5]);
    std::ifstream file(argv[6],std::ios::binary);
    bool plain=std::string(argv[7])=="plain";
    if(!file) throw std::runtime_error("file");
    N total=0;
    for(N x=begin;x<end;x++) {
        I f=plain?I(x):I(x)*x*x-A*I(x)-B;
        if(f%M) continue;
        std::array<N,19> row;
        if(!file.read(reinterpret_cast<char*>(row.data()),sizeof(row)) || row[0]!=N(f/M))
            throw std::runtime_error("endpoint mismatch");
        for(int h=0;h<18;h++) {
            if(!obstruction(row[0]+h,row[h+1])) {
                std::cerr<<"independent check failed at x="<<x<<" n="<<row[0]+h<<" p="<<row[h+1]<<"\n";
                return 1;
            }
        }
        total+=18;
    }
    if(file.peek()!=EOF) throw std::runtime_error("unexpected records");
    std::cout<<total<<" window certificates verified; "<<proved.size()<<" distinct recursive Lucas prime certificates\n";
}
