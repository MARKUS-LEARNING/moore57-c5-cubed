// Second, separately written exhaustive search. usage: search2 group.bin case.txt no4(0/1) part parts seconds
// Works on inverse tables (value -> point), counts with 16-bit counters, prefers the LAST tightest cell.
#include <immintrin.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <vector>
#include <algorithm>
using std::vector; typedef unsigned char u8; typedef unsigned long long U;
struct Perm{u8 v[56];}; // v[y] = the x with t(x)=y
vector<Perm> C; int n; vector<vector<U>> good; __m512i*mask[7]; long long cnt[60]; int deep; int *buf[60];
static bool clash(const Perm&a,const Perm&b){__m512i x=_mm512_maskz_loadu_epi8((1ull<<56)-1,a.v),y=_mm512_maskz_loadu_epi8((1ull<<56)-1,b.v);return _mm512_mask_cmpeq_epi8_mask((1ull<<56)-1,x,y);}
static bool four(const Perm&a,const Perm&b){ // is a^-1 b (as maps: x -> b(a^-1 x) up to conjugation) of order 4 ? given: moves every point
  u8 ai[56],q[56];for(int y=0;y<56;y++)ai[a.v[y]]=y; for(int y=0;y<56;y++)q[y]=ai[b.v[y]]; // q = a o b^-1 on values
  for(int y=0;y<56;y++)if(q[q[q[q[y]]]]!=y)return false;for(int y=0;y<56;y++)if(q[q[y]]!=y)return true;return false;}
static bool dfs(int m,const __m512i*need,int d){
  cnt[d]++;if(d>deep)deep=d;if(d==56)return true;const int*l=buf[d];
  // o1,o2,o3: cells offered by at least one, two, three candidates
  int best=1<<30,by=0,bx=0;for(int b=6;b>=0;b--){__m512i o1=_mm512_setzero_si512(),o2=o1,o3=o1;const __m512i*M=mask[b];for(int k=0;k<m;k++){__m512i t=M[l[k]];o3=_mm512_or_si512(o3,_mm512_and_si512(o2,t));o2=_mm512_or_si512(o2,_mm512_and_si512(o1,t));o1=_mm512_or_si512(o1,t);}
    __m512i all=_mm512_set1_epi64(-1);if(_mm512_test_epi64_mask(_mm512_andnot_si512(o1,need[b]),all))return false;
    for(int j=1;j<3&&best>j;j++){__m512i w=_mm512_andnot_si512(j==1?o2:o3,need[b]);unsigned h=_mm512_test_epi64_mask(w,all);if(h){int i=31-__builtin_clz(h);best=j;by=b*8+i;bx=63-__builtin_clzll(((U*)&w)[i]);}}}
  if(best>2){static thread_local unsigned short c[56*56];memset(c,0,sizeof c);for(int k=0;k<m;k++){const u8*p=C[l[k]].v;unsigned short*r=c;for(int y=0;y<56;y++,r+=56)r[p[y]]++;}
  for(int y=55;y>=0;y--){U w=((const U*)&need[y>>3])[y&7];while(w){int x=63-__builtin_clzll(w);w^=1ull<<x;if(c[y*56+x]<best){best=c[y*56+x];by=y;bx=x;}}}}
  int*e=buf[d+1];for(int k=0;k<m;k++){int t=l[k];if(C[t].v[by]!=bx)continue;const U*g=good[t].data();int z=0;for(int i=0;i<m;i++){int u=l[i];if(g[u>>6]>>(u&63)&1)e[z++]=u;}
    __m512i nd[7];for(int b=0;b<7;b++)nd[b]=_mm512_andnot_si512(mask[b][t],need[b]);if(dfs(z,nd,d+1))return true;}
  return false;}
int main(int a,char**v){auto t0=std::chrono::steady_clock::now();FILE*f=fopen(v[1],"rb");vector<Perm>G;Perm p;u8 r[56];while(fread(r,1,56,f)==56){for(int x=0;x<56;x++)p.v[r[x]]=x;G.push_back(p);}fclose(f);
  bool no4=atoi(v[3]);int part=atoi(v[4]),parts=atoi(v[5]);double lim=atof(v[6]);
  f=fopen(v[2],"r");Perm id,s;int z,q;for(int x=0;x<56;x++){id.v[x]=x;if(fscanf(f,"%d",&z)!=1)return 1;s.v[z]=x;}if(fscanf(f,"%d",&q)!=1)return 1;vector<Perm>first(q);for(auto&w:first)for(int x=0;x<56;x++){if(fscanf(f,"%d",&z)!=1)return 1;w.v[z]=x;}fclose(f);
  for(auto&g:G)if(!clash(g,id)&&!clash(g,s)&&!(no4&&(four(id,g)||four(s,g))))C.push_back(g);n=C.size();
  for(int b=0;b<7;b++){mask[b]=(__m512i*)aligned_alloc(64,64ull*n);for(int t=0;t<n;t++)for(int i=0;i<8;i++)((U*)&mask[b][t])[i]=1ull<<C[t].v[b*8+i];}
  good.assign(n,vector<U>((n+63)/64));for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!clash(C[i],C[j])&&!(no4&&four(C[i],C[j]))){good[i][j>>6]|=1ull<<(j&63);good[j][i>>6]|=1ull<<(i&63);}
  for(auto&b:buf)b=(int*)malloc(4*(n+8));
  __m512i need[7];for(int b=0;b<7;b++)for(int i=0;i<8;i++){int y=b*8+i;((U*)&need[b])[i]=((1ull<<56)-1)&~(1ull<<id.v[y])&~(1ull<<s.v[y]);}
  vector<int> st;if(q==0){ // no list given: every candidate with t(x)=y for the first free cell
    int y=0,x=0;while(x==y||s.v[y]==x)x++;for(int t=0;t<n;t++)if(C[t].v[y]==x)st.push_back(t);}
  else for(auto&w:first)for(int t=0;t<n;t++)if(!memcmp(&C[t],&w,56))st.push_back(t);
  // tasks: depth 4 nodes
  struct T{int a,b;};vector<T>task;vector<int>base(n);long long n3=0;
  for(int t:st){n3++;int m=0;for(int u=0;u<n;u++)if(good[t][u>>6]>>(u&63)&1)base[m++]=u;__m512i nd[7];for(int b=0;b<7;b++)nd[b]=_mm512_andnot_si512(mask[b][t],need[b]);
    vector<int>c(3136);for(int k=0;k<m;k++)for(int y=0;y<56;y++)c[y*56+C[base[k]].v[y]]++;int best=1<<30,cy=0,cx=0;for(int y=0;y<56;y++)for(int x=0;x<56;x++)if(((U*)&nd[y>>3])[y&7]>>x&1&&c[y*56+x]<=best){best=c[y*56+x];cy=y;cx=x;}
    if(best)for(int k=0;k<m;k++)if(C[base[k]].v[cy]==cx)task.push_back({t,base[k]});}
  char rf[200];snprintf(rf,200,"%s.part%d_%d",v[2],part,parts);size_t i=part;if((f=fopen(rf,"r"))){if(fscanf(f,"%zu %d",&i,&deep)!=2)return 1;for(int d=0;d<60;d++)if(fscanf(f,"%lld",&cnt[d])!=1)return 1;fclose(f);}
  bool found=false;for(;i<task.size()&&!found&&std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<lim;i+=parts){auto[t,u]=task[i];int m=0;for(int k=0;k<n;k++)if((good[t][k>>6]&good[u][k>>6])>>(k&63)&1)buf[4][m++]=k;__m512i nd[7];for(int b=0;b<7;b++)nd[b]=_mm512_andnot_si512(_mm512_or_si512(mask[b][t],mask[b][u]),need[b]);found=dfs(m,nd,4);}
  f=fopen(rf,"w");fprintf(f,"%zu %d",i,deep);for(int d=0;d<60;d++)fprintf(f," %lld",cnt[d]);fclose(f);
  printf("%s part %d/%d: candidates %d, starts %lld, tasks %zu, next %zu: %s, deepest %d, nodes",v[2],part,parts,n,n3,task.size(),i,found?"FOUND":i>=task.size()?"NONE, COMPLETE":"paused",deep);for(int d=4;d<=deep;d++)printf(" %d:%lld",d,cnt[d]);puts("");}
