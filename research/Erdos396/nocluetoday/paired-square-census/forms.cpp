// Exhaustive primitive affine-square profiles of width 18. Five squares imply
// two square positions at distance at most four. Their difference of squares
// is slope*delta, so enumerating factor pairs finds every such profile.
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using I = int64_t;

bool square(I n) {
    if (n < 0) return false;
    static const auto remainders = [] { std::array<bool,64> a{}; for(int k=0;k<64;++k) a[k*k%64]=true; return a; }();
    if (!remainders[n%64]) return false;
    I s=std::sqrt(double(n));
    return s*s==n || (s+1)*(s+1)==n || (s-1)*(s-1)==n;
}

int main(int argc,char**argv) {
    int limit = argc == 2 ? std::stoi(argv[1]) : 50000;
    for(I m=1;m<=limit;m++) {
        std::set<I> bases;
        for(I d=1;d<=4;d++) {
            I v=m*d;
            for(I f=1;f*f<=v;f++) {
                if(v%f) continue;
                I g=v/f;
                if((f+g)%2) continue;
                I root=(g-f)/2;
                bases.insert(root*root);
            }
        }
        std::map<I,uint32_t> profiles;
        for(I z:bases) {
            uint64_t mask=0;
            for(int j=-17;j<=17;j++) if(square(z+j*m)) mask|=uint64_t(1)<<(j+17);
            for(int i=0;i<18;i++) {
                uint32_t signs=(mask>>(17-i)) & ((1u<<18)-1);
                if(std::popcount(signs)<5) continue;
                I c=z-i*m;
                I common=std::gcd(m,c);
                bool primitive=true;
                for(I g=2;g*g<=common;g++) if(common%(g*g)==0) {primitive=false;break;}
                if(primitive) profiles[c]=signs;
            }
        }
        for(auto [c,mask]:profiles) std::cout<<m<<','<<c<<','<<mask<<'\n';
    }
}
