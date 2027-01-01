// The search that found the graphs. A group H of order 56 moves the points inside every branch; a group K permutes the
// branches, in q orbits of size |K|, so there are t = q|K| branches.
// Join from branch p to branch r: x -> x*c[p][r], with c in H, c[r][p] = c[p][r]^-1 and c[kp][kr] = c[p][r] (up to the twist).
// Simulated annealing on all joins at once. Cost = repeated values among direct joins and two-step walks, over all pairs of
// branches. Cost 0 means: no triangle and no 4-cycle.
//
//   g++ -O3 -march=native -o search search.cpp
//   ./search H K q SECONDS SEED OUTFILE T0 T1 M [TWIST]
// H: 0 cyclic, 1 = 2^3:7, 2 dihedral, 3 = 7:8.   K: n > 0 cyclic of order n, -21 = 7:3, -1000-m dihedral of order 2m, -20, -27, -39 (see K_).
// T0, T1: start and end temperature.  M: millions of moves per start.
// TWIST: 0 none, m > 1 multiplies rotations by m, -1 the field automorphism of 2^3:7.
#include <bits/stdc++.h>
using namespace std;typedef vector<vector<int>> VV;mt19937_64 r;
VV cyc(int n){VV M(n,vector<int>(n));for(int a=0;a<n;a++)for(int b=0;b<n;b++)M[a][b]=(a+b)%n;return M;}
VV semi(int a,int b,int m){VV M(a*b,vector<int>(a*b));vector<int> p(b,1);for(int i=1;i<b;i++)p[i]=p[i-1]*m%a;for(int x=0;x<a*b;x++)for(int y=0;y<a*b;y++)M[x][y]=(x/b+p[x%b]*(y/b))%a*b+(x%b+y%b)%b;return M;}
VV f8(){auto mul=[](int a,int b){int z=0;for(int i=0;i<3;i++)if(b>>i&1)z^=a<<i;for(int i=4;i>=3;i--)if(z>>i&1)z^=11<<(i-3);return z;};int p[7]={1};for(int i=1;i<7;i++)p[i]=mul(p[i-1],2);VV M(56,vector<int>(56));for(int x=0;x<56;x++)for(int y=0;y<56;y++)M[x][y]=((x/7)^mul(p[x%7],y/7))*7+(x%7+y%7)%7;return M;}
VV K_(int t){if(t>0)return cyc(t);if(t==-21)return semi(7,3,2);if(t<=-1000)return semi(-t-1000,2,-t-1001);if(t==-20)return semi(5,4,2);if(t==-27)return semi(9,3,4);if(t==-39)return semi(13,3,3);abort();}
int main(int ac,char**v){int ht=atoi(v[1]);VV H=ht==0?cyc(56):ht==1?f8():ht==2?semi(28,2,27):semi(7,8,6);VV K=K_(atoi(v[2]));int q=atoi(v[3]);double lim=atof(v[4]);r.seed(atoi(v[5]));double T0=atof(v[7]),T1=atof(v[8]);long mv=atof(v[9])*1e6;int kn=K.size(),t=q*kn;const int n=56;int at=ac>10?atoi(v[10]):0; // twist: 0 none, m>1 multiply (H0: x->mx; H2: rotation->m*rotation), -1 field automorphism of 2^3:7

 vector<int> hi(n),ki(kn);for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(!H[a][b])hi[a]=b;for(int a=0;a<kn;a++)for(int b=0;b<kn;b++)if(!K[a][b])ki[a]=b;vector<int> inv2;for(int a=0;a<n;a++)if(!H[a][a])inv2.push_back(a);

 vector<int> al(n);iota(al.begin(),al.end(),0);if(at==-1){auto sq=[](int a){auto mul=[](int a,int b){int z=0;for(int i=0;i<3;i++)if(b>>i&1)z^=a<<i;for(int i=4;i>=3;i--)if(z>>i&1)z^=11<<(i-3);return z;};return mul(a,a);};for(int x=0;x<n;x++)al[x]=sq(x/7)*7+(x%7*2)%7;}
 else if(at>1){if(ht==0)for(int x=0;x<n;x++)al[x]=x*at%56;if(ht==2)for(int x=0;x<n;x++)al[x]=(x/2*at%28)*2+x%2;}
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)assert(al[H[a][b]]==H[al[a]][al[b]]);
 vector<vector<int>> pw(kn,vector<int>(n));{int kt=atoi(v[2]);int b=kt>0?kt:kt==-21||kt==-27||kt==-39?3:kt==-20?4:2;for(int k=0;k<kn;k++){iota(pw[k].begin(),pw[k].end(),0);for(int z=0;z<k%b;z++)for(int&x:pw[k])x=al[x];}
  for(int a=0;a<kn;a++)for(int b2=0;b2<kn;b2++)for(int x=0;x<n;x++)assert(pw[K[a][b2]][x]==pw[a][pw[b2][x]]);}
 // branch (i,k)=i*kn+k ; edge orbits
 vector<vector<pair<int,int>>> E;vector<vector<int>> G,sf_;vector<char> self;vector<vector<char>> done(t,vector<char>(t,0));for(int p=0;p<t;p++)for(int s=0;s<t;s++)if(p!=s&&!done[p][s]){vector<pair<int,int>> o;vector<int> go;int sg_=-1;bool sf=false;for(int g=0;g<kn;g++){int a=p/kn*kn+K[g][p%kn],b=s/kn*kn+K[g][s%kn];if(done[a][b])continue;o.push_back({a,b});go.push_back(g);done[a][b]=1;if(a==s&&b==p){sf=true;sg_=g;}}for(auto&e:o){done[e.second][e.first]=1;}
   if(sf){vector<pair<int,int>> z;set<pair<int,int>> S;vector<int> g2;for(size_t i=0;i<o.size();i++){auto e=o[i];if(!S.count({e.second,e.first})){S.insert(e);z.push_back(e);g2.push_back(go[i]);}}o=z;go=g2;}E.push_back(o);G.push_back(go);vector<int> okh;if(sf)for(int h=0;h<n;h++)if(pw[sg_][h]==hi[h])okh.push_back(h);sf_.push_back(okh);self.push_back(sf);}
 int m=E.size();static int c[80][80];static unsigned char F[80][80][56];long cur=0;auto add=[&](int a,int b,int h){cur+=F[a][b][h]++;};auto rem=[&](int a,int b,int h){cur-=--F[a][b][h];};
 // directed a->b with value h and reverse
 auto put=[&](int a,int b,int h,int sg){for(int z=0;z<2;z++){if(sg>0)add(a,b,h);else rem(a,b,h);for(int l=0;l<t;l++)if(l!=a&&l!=b&&c[b][l]>=0){int w=H[h][c[b][l]],w2=hi[w];if(sg>0){add(a,l,w);add(l,a,w2);}else{rem(a,l,w);rem(l,a,w2);}}swap(a,b);h=hi[h];}};
 auto setE=[&](int e,int h){for(auto&x:E[e]){c[x.first][x.second]=-1;c[x.second][x.first]=-1;}(void)h;};
 auto on=[&](int e,int h0){for(size_t i=0;i<E[e].size();i++){auto&x=E[e][i];int h=pw[G[e][i]][h0];put(x.first,x.second,h,1);c[x.first][x.second]=h;c[x.second][x.first]=hi[h];}};auto off=[&](int e){for(auto it=E[e].rbegin();it!=E[e].rend();++it){int h=c[it->first][it->second];c[it->first][it->second]=c[it->second][it->first]=-1;put(it->first,it->second,h,-1);}};(void)setE;
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};map<long,int> res;int sol=0;ofstream out(v[6],ios::app);long tot=0;
 while(el()<lim){memset(F,0,sizeof F);memset(c,-1,sizeof c);cur=0;vector<int> val(m);auto rnd=[&](int e){return self[e]?sf_[e][r()%sf_[e].size()]:int(r()%n);};for(int e=0;e<m;e++){val[e]=rnd(e);on(e,val[e]);}long best=cur;
  for(long i=0;i<mv&&cur;i++){if(!(i&255)&&el()>lim)break;tot++;double T=T0*pow(T1/T0,double(i)/mv);int e=r()%m,h=rnd(e),o=val[e];if(h==o)continue;long b=cur;off(e);on(e,h);double d=double(cur-b)/(2*kn);if(d<=0||exp(-d/T)*1.8446744073709552e19>r()){val[e]=h;best=min(best,cur);}else{off(e);on(e,o);}}
  res[best/(2*kn)]++;if(!cur){sol++;out<<t<<" "<<ht<<" "<<v[2]<<","<<at<<" "<<q;for(int a=0;a<t;a++)for(int b=0;b<t;b++)out<<" "<<(a==b?-1:c[a][b]);out<<endl;}}
 printf("H%d K%s twist %d q%d t=%d vars %d: solutions %d, moves %ld, best costs",ht,v[2],at,q,t,m,sol,tot);int z=0;for(auto&x:res)if(z++<4)printf(" %ld:%d",x.first,x.second);puts("");}
