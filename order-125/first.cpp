// Pentagonal arrays: 100 columns of 5 symbols (10 symbols), closed under cyclic shift, any two rows show every pair once, f constant columns.
// Blocks = cyclic 5-tuples. Each block covers 5 ordered pairs at distance 1 and 5 at distance 2. Exact cover of 100+100 pairs.
#include <bits/stdc++.h>
using namespace std; const int N=NN,NQ=N*N; typedef array<uint64_t,4> B; typedef array<signed char,5> T; typedef unsigned long long ull;
struct Bl{T t;B m;}; vector<Bl> all; int f;
static inline bool disj(const B&a,const B&b){return !((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3]));}
static bool mk(const T&t,B&m){m={0,0,0,0};for(int d=1;d<=2;d++)for(int i=0;i<5;i++){int k=(d-1)*NQ+N*t[i]+t[(i+d)%5];if(m[k>>6]>>(k&63)&1)return false;m[k>>6]|=1ull<<(k&63);}return true;}
typedef vector<T> C;
// canonical form under symbol renaming (symbols <f and >=f separately), rotation, and the multiplier group of Z5
C canon(const C&c){ int n=c.size(); C best; bool have=false; vector<int> o(n);
  for(int mu=1;mu<5;mu++){ C d=c; for(auto&t:d){T u;for(int i=0;i<5;i++)u[i]=t[(i*mu)%5];t=u;}
    function<void(int,int,array<int,16>,int,int,C&,bool)> go=[&](int k,int used,array<int,16> mp,int a,int b,C&cur,bool less){
      if(k==n){ if(!have||cur<best){best=cur;have=true;} return;}
      for(int i=0;i<n;i++)if(!(used>>i&1))for(int r=0;r<5;r++){ auto mp2=mp;int a2=a,b2=b;T u; for(int j=0;j<5;j++){int s=d[i][(j+r)%5]; if(mp2[s]<0)mp2[s]=s<f?a2++:b2++; u[j]=mp2[s];}
        if(have&&k<(int)best.size()){ bool eq=true;for(int q=0;q<k;q++)if(cur[q]!=best[q]){eq=false;break;} if(eq&&u>best[k])continue; }
        cur.push_back(u);go(k+1,used|1<<i,mp2,a2,b2,cur,less);cur.pop_back(); } };
    array<int,16> mp;mp.fill(-1);C cur;go(0,0,mp,0,f,cur,false); }
  return best; }
ull nodes=0,sols=0; int NB;
struct S{vector<int> c;B cov;};
int pick(const vector<int>&c,const B&cov,int&best){ static thread_local int cnt[256]; memset(cnt,0,sizeof cnt); for(int i:c){const B&m=all[i].m;for(int w=0;w<4;w++){ull x=m[w];while(x){cnt[w*64+__builtin_ctzll(x)]++;x&=x-1;}}}
  best=1<<30;int it=-1;for(int k=0;k<2*NQ;k++)if(!(cov[k>>6]>>(k&63)&1)&&cnt[k]<best){best=cnt[k];it=k;} return it;}
C cur; mt19937_64 rng(7);
void dfs(const vector<int>&c,const B&cov,int d,ull lim){ if(nodes>lim)return; nodes++; if(d==NB){sols++;printf("SOL");for(auto&t:cur){printf(" ");for(int x:t)putchar('0'+x);}puts("");fflush(stdout);return;}
  int b;int it=pick(c,cov,b); if(b==0)return; for(int i:c)if(all[i].m[it>>6]>>(it&63)&1){B n=cov;for(int w=0;w<4;w++)n[w]|=all[i].m[w];vector<int> e;for(int j:c)if(disj(all[j].m,all[i].m))e.push_back(j);cur.push_back(all[i].t);dfs(e,n,d+1,lim);cur.pop_back();} }
double knuth(vector<int> c,B cov,int d,double*lev){double w=1,s=1;while(d<NB){int b;int it=pick(c,cov,b);if(!b)break;vector<int> o;for(int i:c)if(all[i].m[it>>6]>>(it&63)&1)o.push_back(i);w*=o.size();s+=w;d++;lev[d]+=w;int i=o[rng()%o.size()];for(int q=0;q<4;q++)cov[q]|=all[i].m[q];vector<int>e;for(int j:c)if(disj(all[j].m,all[i].m))e.push_back(j);c=e;}return s;}
int main(int a,char**v){ f=atoi(v[1]);int L=atoi(v[2]);string mode=v[3]; NB=(NQ-f)/5; B cov0={0,0,0,0};
  for(int s=0;s<f;s++)for(int d=0;d<2;d++){int k=d*NQ+(N+1)*s;cov0[k>>6]|=1ull<<(k&63);}
  for(int x=0;x<N*N*N*N*N;x++){T t;int y=x;for(int i=0;i<5;i++){t[i]=y%N;y/=N;}T m=t;for(int r=1;r<5;r++){T u;for(int i=0;i<5;i++)u[i]=t[(i+r)%5];m=min(m,u);}if(m!=t)continue;Bl b;b.t=t;if(!mk(t,b.m)||!disj(b.m,cov0))continue;all.push_back(b);}
  set<C> lev={C{}}; auto state=[&](const C&c){S s;s.cov=cov0;for(auto&t:c){B m;mk(t,m);for(int w=0;w<4;w++)s.cov[w]|=m[w];}for(int i=0;i<(int)all.size();i++)if(disj(all[i].m,s.cov))s.c.push_back(i);return s;};
  fprintf(stderr,"blocks %zu need %d\n",all.size(),NB);
  for(int l=0;l<L;l++){set<C> nx;for(auto&c:lev){S s=state(c);int b;int it=pick(s.c,s.cov,b);for(int i:s.c)if(all[i].m[it>>6]>>(it&63)&1){C e=c;e.push_back(all[i].t);nx.insert(canon(e));}}lev=nx;fprintf(stderr,"level %d classes %zu\n",l+1,lev.size());}
  vector<C> R(lev.begin(),lev.end());
  if(mode=="est"){int n=atoi(v[4]);double tot=0;double le[21]={0};for(int i=0;i<n;i++){S s=state(R[rng()%R.size()]);tot+=knuth(s.c,s.cov,L,le);}printf("f=%d estimated nodes %.3g\n",f,tot/n*R.size());for(int d=L+1;d<=NB;d++)printf(" %d:%.2g",d,le[d]/n*R.size());puts("");return 0;}
  int mod=atoi(v[4]),res=atoi(v[5]);shuffle(R.begin(),R.end(),mt19937(1));for(int i=res;i<(int)R.size();i+=mod){S s=state(R[i]);cur=R[i];ull n0=nodes;dfs(s.c,s.cov,L,~0ull);printf("%d nodes %llu sols %llu\n",i,nodes-n0,sols);fflush(stdout);}
}
