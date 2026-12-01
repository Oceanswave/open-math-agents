#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
int main() {
 for (int n=2;n<=7;n++) {
  int u=(1<<n)-1,e=n*(n-1)/2; std::vector<int> cuts;
  for(int s=0;s<=u;s++) if(std::popcount((unsigned)s)==n/2 && (n%2 || s<(u^s))) cuts.push_back(s);
  std::uint64_t any=0,marked=0,maxcuts=0;
  for(unsigned g=0;g<(1u<<e);g++) {
   int adj[7]={},k=0;
   for(int i=0;i<n;i++) for(int j=i+1;j<n;j++,k++) if(g>>k&1) {adj[i]|=1<<j;adj[j]|=1<<i;}
   int count=0;
   for(int s:cuts) {
    bool ok=true;
    for(int i=0;i<n && ok;i++){unsigned side=(s>>i&1)?s:u^s; int w=adj[i]; ok=2*std::popcount(w&side)>std::popcount((unsigned)w);}
    count+=ok;
   }
   any+=count>0;marked+=count;if((unsigned)count>maxcuts)maxcuts=count;
  }
  std::printf("n=%d friendly_graphs=%llu all_graphs=%u marked=%llu max_cuts=%llu\n",n,(unsigned long long)any,1u<<e,(unsigned long long)marked,(unsigned long long)maxcuts);
 }
}
