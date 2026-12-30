// Exhaustive search: 56 permutations in G, exactly one taking x to y for all x,y, containing 1 and a given base element.
// usage: search1 gens base(56 numbers file line k) forbiddenClassFile mode(est/run) arg part parts
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef array<unsigned char,56> P; typedef unsigned short u16;
vector<P> q; vector<int> der; int n; vector<vector<uint64_t>> comp; 
struct Node{vector<int> c;};
long long nodes=0,byd[60];int maxd=0;
static inline bool dis(const P&a,const P&b){for(int i=0;i<56;i++)if(a[i]==b[i])return false;return true;}
vector<P> E; // candidate elements
bool usedrow[60][3136];
// choose cell: returns min count and the cell; cnt over candidates
int choose(const vector<int>&c,const vector<char>&cov,int&cell){static thread_local int cnt[3136];memset(cnt,0,sizeof cnt);
 for(int t:c){const P&p=E[t];for(int i=0;i<56;i++)cnt[i*56+p[i]]++;}
 int b=1<<30;for(int k=0;k<3136;k++)if(!cov[k]&&cnt[k]<b){b=cnt[k];cell=k;if(!b)return 0;}return b;}
inline bool ok(int a,int b){return comp[a][b>>6]>>(b&63)&1;}
vector<int> chosen;
bool dfs(vector<int>&c,vector<char>&cov,int d){nodes++;byd[d]++;maxd=max(maxd,d);if(d==56){printf("FOUND\n");for(int s:chosen){for(int i=0;i<56;i++)printf("%d ",E[s][i]);puts("");}fflush(stdout);return true;}
 if((int)c.size()<56-d)return false;int cell=0;int b=choose(c,cov,cell);if(b==0)return false;
 int x=cell/56,y=cell%56;for(int t:c)if(E[t][x]==y){vector<int>e;e.reserve(c.size()/2);for(int u:c)if(ok(t,u))e.push_back(u);
  for(int i=0;i<56;i++)cov[i*56+E[t][i]]=1;chosen.push_back(t);bool r=dfs(e,cov,d+1);chosen.pop_back();for(int i=0;i<56;i++)cov[i*56+E[t][i]]=0;if(r)return true;}
 return false;}

typedef vector<uint64_t> BS; vector<array<uint64_t,56>> HOT; int WN;
// same rule as choose(): smallest count, first cell in order; counts kept as binary planes

typedef uint64_t V8 __attribute__((vector_size(64)));
static V8* BL[7]; // BL[b][t]: rows 8b..8b+7 of candidate t, one bit per value
static inline bool any8(const V8&v){return _mm512_test_epi64_mask((__m512i)v,(__m512i)v);}
static int L[60][50000];
// returns smallest count over uncovered cells (0 as soon as an empty cell is met), first cell in order
static int fastmin(const int*l,int m,const V8*unc,int&cell){
 for(int b=0;b<7;b++){V8 o={0};const V8*B=BL[b];for(int k=0;k<m;k++)o|=B[l[k]];if(any8(unc[b]&~o))return 0;}
 int best=1<<30;
 for(int b=0;b<7;b++){V8 pl[17];int np=0;const V8*B=BL[b];
  np=0;while((1<<np)<=m)np++;for(int p=0;p<np;p++)pl[p]=V8{0};
  for(int k=0;k<m;k+=7){V8 s0={0},s1={0},s2={0};int en=min(m,k+7);for(int q=k;q<en;q++){V8 c=B[l[q]],t=s0&c;s0^=c;c=t;t=s1&c;s1^=c;s2^=t;}
   V8 car={0},in[3]={s0,s1,s2};for(int p=0;p<np;p++){V8 a=pl[p],x=p<3?in[p]:V8{0},h=a^x;pl[p]=h^car;car=(a&x)|(car&h);}}
  V8 mk=unc[b];if(!any8(mk))continue;int val=0;for(int p=np-1;p>=0;p--){V8 t=mk&~pl[p];if(any8(t))mk=t;else val|=1<<p;}
  if(val<best){best=val;for(int i=0;i<8;i++)if(mk[i]){cell=(b*8+i)*56+__builtin_ctzll(mk[i]);break;}}}
 return best;}
bool fdfs(int m,const V8*unc,int d){nodes++;byd[d]++;maxd=max(maxd,d);if(d==56){printf("FOUND\n");return true;}
 if(m<56-d)return false;int cell=0;const int*l=L[d];int b=fastmin(l,m,unc,cell);if(!b)return false;int x=cell/56,y=cell%56;
 for(int k=0;k<m;k++){int t=l[k];if(E[t][x]!=y)continue;const uint64_t*q=comp[t].data();int*e=L[d+1];int z=0;for(int i=0;i<m;i++){int u=l[i];e[z]=u;z+=q[u>>6]>>(u&63)&1;}
  V8 un[7];for(int i=0;i<7;i++)un[i]=unc[i]&~BL[i][t];if(fdfs(z,un,d+1))return true;}
 return false;}
int main(int c,char**v){ifstream f(v[1]);vector<P>g;int z;vector<int>all;while(f>>z)all.push_back(z-1);for(size_t i=0;i+56<=all.size();i+=56){P x;for(int k=0;k<56;k++)x[k]=all[i+k];g.push_back(x);}
 vector<P>N; {ifstream h("g5.txt");vector<int>a;while(h>>z)a.push_back(z-1);for(size_t i=0;i+56<=a.size();i+=56){P x;for(int k=0;k<56;k++)x[k]=a[i+k];N.push_back(x);}}
 P id;iota(id.begin(),id.end(),0);set<P>S{id};q={id};for(size_t i=0;i<q.size();i++)for(auto&h:g){P r;for(int k=0;k<56;k++)r[k]=h[q[i][k]];if(S.insert(r).second)q.push_back(r);}
 auto cls=[&](P r){set<P>K{r};vector<P>w{r};for(size_t i=0;i<w.size();i++)for(auto&h:N){P t;for(int k=0;k<56;k++)t[h[k]]=h[w[i][k]];if(K.insert(t).second)w.push_back(t);}return K;};
 // classes of derangements under the normaliser, ordered as listed in fix file
 int which=v[1][1]-'0';ifstream ff(string("fix")+char('0'+which)+".txt");string l;vector<set<P>>C;vector<P>rep;vector<int>ord;while(getline(ff,l)){stringstream ss(l);int o,s,m;ss>>o>>s>>m;P r;for(auto&x:r){int t;ss>>t;x=t;}C.push_back(cls(r));rep.push_back(r);ord.push_back(o);}
 int base=atoi(v[2]);set<int>forb;{stringstream ss(v[3]);string t;while(getline(ss,t,','))if(t!="-")forb.insert(stoi(t));}
 fprintf(stderr,"base order %d class size %zu\n",ord[base],C[base].size());
 auto allowed=[&](const P&a,const P&b){ // a^-1 b not in a forbidden class, and derangement
  if(!dis(a,b))return false;if(forb.empty())return true;P r;for(int i=0;i<56;i++)r[a[i]]=b[i];for(int k:forb)if(C[k].count(r))return false;return true;};
 P s2=rep[base];for(auto&t:q)if(allowed(id,t)&&allowed(s2,t))E.push_back(t);n=E.size();
 fprintf(stderr,"candidates %d\n",n);comp.assign(n,vector<uint64_t>((n+63)/64));
 // forbidden classes hashed for speed
 #pragma omp parallel for schedule(dynamic,64)
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(allowed(E[i],E[j]))comp[i][j>>6]|=1ull<<(j&63);
 vector<int>a(n);iota(a.begin(),a.end(),0);vector<char>cov(3136,0);for(int i=0;i<56;i++)cov[i*56+i]=cov[i*56+s2[i]]=1;
 string mode=v[4];double lim=atof(v[5]);mt19937 R(atoi(v[6]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 if(mode=="est"){vector<double>sum(60,0);long k=0;while(el()<lim){k++;vector<int>cc=a;vector<char>cv=cov;double w=1;for(int d=2;;d++){sum[d]+=w;maxd=max(maxd,d);int cell;if((int)cc.size()<56-d)break;int b=choose(cc,cv,cell);if(!b)break;vector<int>o;for(int t:cc)if(E[t][cell/56]==cell%56)o.push_back(t);w*=b;int t=o[R()%b];vector<int>e;for(int u:cc)if(ok(t,u))e.push_back(u);for(int i=0;i<56;i++)cv[i*56+E[t][i]]=1;cc=e;}}
  printf("%s base %s: probes %ld, estimated nodes by depth:",v[1],v[2],k);double T=0;for(int d=2;d<=maxd;d++){printf(" %d:%.3g",d,sum[d]/k);T+=sum[d]/k;}printf(" total %.3g\n",T);}

 // symmetries of the pair {1,s2}: conjugation by elements commuting with s2, t -> t^-1 s2, and t -> s2^-1 t followed by a conjugation
 vector<int> first;int fcell=-1; if(c>8&&string(v[8])=="sym"){
  set<P>NS{id};vector<P>nq{id};for(size_t i=0;i<nq.size();i++)for(auto&h:N){P r;for(int k=0;k<56;k++)r[k]=h[nq[i][k]];if(NS.insert(r).second)nq.push_back(r);}
  auto conj=[&](const P&h,const P&w){P t;for(int k=0;k<56;k++)t[h[k]]=h[w[k]];return t;};P si;for(int k=0;k<56;k++)si[s2[k]]=k;
  typedef vector<u16> CM;vector<CM> gen;bool got=false;for(auto&h:nq){if(conj(h,s2)==s2){CM m(3136);for(int x=0;x<56;x++)for(int y=0;y<56;y++)m[x*56+y]=h[x]*56+h[y];gen.push_back(m);}
   if(!got&&conj(h,si)==s2){got=true;CM m(3136);for(int x=0;x<56;x++)for(int y=0;y<56;y++)m[x*56+y]=h[s2[x]]*56+h[y];gen.push_back(m);}}
  {CM m(3136);for(int x=0;x<56;x++)for(int y=0;y<56;y++)m[x*56+y]=y*56+s2[x];gen.push_back(m);}
  CM e(3136);iota(e.begin(),e.end(),0);set<CM>GS{e};vector<CM>gq{e};for(size_t i=0;i<gq.size();i++)for(auto&h:gen){CM r(3136);for(int k=0;k<3136;k++)r[k]=h[gq[i][k]];if(GS.insert(r).second)gq.push_back(r);}
  map<P,int>pos;for(int i=0;i<n;i++)pos[E[i]]=i;
  auto act=[&](const CM&m,int t){P r;for(int x=0;x<56;x++){int z=m[x*56+E[t][x]];r[z/56]=z%56;}auto it=pos.find(r);if(it==pos.end()){printf("symmetry error\n");exit(1);}return it->second;};
  vector<vector<int>>per(gq.size(),vector<int>(n));for(size_t i=0;i<gq.size();i++)for(int t=0;t<n;t++)per[i][t]=act(gq[i],t);
  // the maps must preserve compatibility
  for(int k=0;k<200000;k++){size_t i=R()%gq.size();int x=R()%n,y=R()%n;if(ok(x,y)!=ok(per[i][x],per[i][y])){printf("symmetry error 2\n");exit(1);}}
  size_t bo=1e9;for(int ce=0;ce<3136;ce++)if(!cov[ce]){vector<size_t>st;for(size_t i=0;i<gq.size();i++)if(gq[i][ce]==ce)st.push_back(i);vector<int>rp;for(int t=0;t<n;t++)if(E[t][ce/56]==ce%56){bool mn=true;for(size_t i:st)if(per[i][t]<t){mn=false;break;}if(mn)rp.push_back(t);}if(rp.size()<bo){bo=rp.size();fcell=ce;first=rp;}}
  fprintf(stderr,"symmetry group %zu, first cell %d, %zu representatives\n",gq.size(),fcell,first.size());}
 if(mode=="run"){int part=atoi(v[6]),parts=atoi(v[7]);
  struct Task{vector<int>ch;};vector<Task>T;
  // tasks = all nodes at depth 4
  function<void(vector<int>&,vector<char>&,int)> gen=[&](vector<int>&cc,vector<char>&cv,int d){if(d==4){T.push_back({chosen});return;}nodes++;byd[d]++;int cell=0;int b=choose(cc,cv,cell);if(!b)return;bool sy=d==2&&fcell>=0;if(sy)cell=fcell;
   for(int t:cc)if(E[t][cell/56]==cell%56&&(!sy||find(first.begin(),first.end(),t)!=first.end())){vector<int>e;for(int u:cc)if(ok(t,u))e.push_back(u);for(int i=0;i<56;i++)cv[i*56+E[t][i]]=1;chosen.push_back(t);gen(e,cv,d+1);chosen.pop_back();for(int i=0;i<56;i++)cv[i*56+E[t][i]]=0;}};
  gen(a,cov,2);WN=(n+63)/64;for(int b=0;b<7;b++){BL[b]=(V8*)aligned_alloc(64,64*(size_t)n);for(int t=0;t<n;t++)for(int i=0;i<8;i++)BL[b][t][i]=1ull<<E[t][b*8+i];}
  size_t lo=T.size()*part/parts,hi=T.size()*(part+1)/parts,next=lo;
  // resume file: one line per finished task range
  string rf=string(fcell>=0?"gsdone_":"gdone_")+v[1][1]+"_"+v[2]+"_"+to_string(part)+"_"+to_string(parts);{ifstream r(rf);long a1,b1;while(r>>a1>>b1){next=a1;for(int d=0;d<60;d++){long long z;r>>z;if(d)byd[d]=z;else maxd=z;}}}
  if(next>lo)fprintf(stderr,"resume at %zu\n",next);
  size_t i=next;bool found=false;for(;i<hi&&el()<lim;i++){vector<int>cc;for(int u=0;u<n;u++)if(ok(T[i].ch[0],u)&&ok(T[i].ch[1],u))cc.push_back(u);vector<char>cv=cov;for(int t:T[i].ch)for(int k=0;k<56;k++)cv[k*56+E[t][k]]=1;chosen=T[i].ch;
   V8 un[7];for(int x=0;x<56;x++){uint64_t z=0;for(int y=0;y<56;y++)if(!cv[x*56+y])z|=1ull<<y;un[x/8][x%8]=z;}for(size_t u=0;u<cc.size();u++)L[4][u]=cc[u];
   if(fdfs(cc.size(),un,4)){found=true;break;}}
  ofstream w(rf);w<<i<<" "<<hi<<" "<<maxd;for(int d=1;d<60;d++)w<<" "<<byd[d];w<<"\n";
  printf("%s base %s part %d/%d: tasks %zu..%zu of %zu, at %zu %s%s, deepest %d, nodes",v[1],v[2],part,parts,lo,hi,T.size(),i,i>=hi?"COMPLETE":"paused",found?" FOUND":"",maxd);for(int d=2;d<=maxd;d++)printf(" %d:%lld",d,byd[d]);puts("");}
}
