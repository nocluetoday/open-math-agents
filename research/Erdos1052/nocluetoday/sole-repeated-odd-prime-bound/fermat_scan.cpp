#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <numeric>

using U = std::uint64_t;
using W = __uint128_t;
constexpr U B = 5500000000000ULL;

int main() {
  // Trial division in small prime progressions filters only certified composites.
  // Every surviving integer, prime or composite, receives the same modular test.
  std::vector<unsigned> primes;
  for (unsigned p=5;p<=2000;p+=2) {
    bool prime=p%3!=0;
    for(unsigned q:primes) {
      if (q*q>p) break;
      if (p%q==0){prime=false;break;}
    }
    if(prime)primes.push_back(p);
  }
  for(unsigned k=14;k<=41;++k) {
    U step=U(1)<<(k+1);
    U jfirst = (step%3==1)?1:2; // 1+step*j = 2 modulo 3
    U first=1+step*jfirst, stride=3*step;
    U count=first>B?0:1+(B-first)/stride;
    U tested=0;
    for(U block=0;block<count;block+=1048576) {
      U len=std::min<U>(1048576,count-block);
      std::vector<unsigned char> candidate(len,1);
      U start=first+block*stride;
      for(unsigned p:primes) {
        U index=0;
        while ((start%p+(stride%p)*index)%p!=0)++index;
        for(U t=index;t<len;t+=p)
          if (start+t*stride>p) candidate[t]=0;
      }
      for(U i=0;i<len;++i) if(candidate[i]) {
        ++tested;
        U z=start+i*stride, v=2;
        for(unsigned j=0;j<k;++j)v=static_cast<U>((W(v)*v)%z);
        if(v==z-1) std::printf("HIT %u %llu\n",k,(unsigned long long)z);
      }
    }
    std::printf("level %u, progression %llu, tested %llu\n",k,(unsigned long long)count,(unsigned long long)tested);
    std::fflush(stdout);
  }
}
