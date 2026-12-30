// Independent check: no 4 signed rows. Candidates for a row compatible with rows 1,2 are generated sign-pattern first, no symmetry reduction afterwards; all pairs tested.
#include <bits/stdc++.h>
#include <thread>
using namespace std; struct C{unsigned m; unsigned char v[20];};
int main(){ // column id = 10*s1+5*s2+v2
 vector<C> L; int perm[120][5];{int p[5]={0,1,2,3,4},k=0;do{memcpy(perm[k++],p,20);}while(next_permutation(p,p+5));}
 for(unsigned m=0;m<(1u<<20);m++){ if(m&1)continue; bool ok=true; int cnt[4];for(int q=0;q<4;q++)cnt[q]=__builtin_popcount(m>>(5*q)&31);
  // sides of row3 meet each side of rows 1 and 2 in 5 columns
  if(cnt[0]+cnt[1]!=5||cnt[2]+cnt[3]!=5||cnt[0]+cnt[2]!=5||cnt[1]+cnt[3]!=5)continue;
  vector<array<int,20>> half[2]; 
  for(int s=0;s<2;s++){ vector<int> A[2]; for(int c=0;c<20;c++)if((int)(m>>c&1)==s)A[c/10].push_back(c);
   for(auto&p:perm)for(auto&q:perm){ array<int,20> v; v.fill(-1); for(int i=0;i<5;i++){v[A[0][i]]=p[i];v[A[1][i]]=q[i];} int f=0;while(v[f]<0)f++; if(v[f])continue; // own shift
     int u[2]={0,0}; for(int c=0;c<20;c++)if(v[c]>=0)u[c/5%2]|=1<<((v[c]-c%5+5)%5); if(u[0]==31&&u[1]==31)half[s].push_back(v);} }
  for(auto&a:half[0])for(auto&b:half[1]){C x;x.m=m;for(int c=0;c<20;c++)x.v[c]=a[c]>=0?a[c]:b[c];L.push_back(x);} }
 size_t N=L.size(); printf("candidates %zu\n",N); fflush(stdout);
 // group by sign mask
 map<unsigned,vector<int>> by; for(size_t i=0;i<N;i++)by[L[i].m].push_back(i); vector<pair<unsigned,vector<int>>> g(by.begin(),by.end()); printf("sign masks %zu\n",g.size());fflush(stdout);
 atomic<size_t> nx(0); atomic<long> tested(0),found(0); vector<thread> th; for(int t=0;t<4;t++)th.emplace_back([&]{ size_t a; long tc=0; while((a=nx++)<g.size()){ for(size_t b=a+1;b<g.size();b++){ unsigned ma=g[a].first,mb=g[b].first; if(__builtin_popcount(ma&mb)!=5)continue; 
   unsigned cell[4]={ma&mb,ma&~mb,~ma&mb&0xFFFFF,~ma&~mb&0xFFFFF}; int cc[4][5]; for(int q=0;q<4;q++){int k=0;for(int c=0;c<20;c++)if(cell[q]>>c&1)cc[q][k++]=c;}
   for(int i:g[a].second)for(int j:g[b].second){ tc++; auto*x=L[i].v;auto*y=L[j].v; bool ok=true; for(int q=0;q<4&&ok;q++){unsigned u=0;for(int k=0;k<5;k++)u|=1u<<(x[cc[q][k]]+5-y[cc[q][k]]); u=(u|u>>5)&31; ok=u==31;} if(ok)found++; } } } tested+=tc;}); for(auto&t:th)t.join();
 printf("pairs tested %ld compatible pairs (= 4-row systems) %ld\n",tested.load(),found.load()); }
