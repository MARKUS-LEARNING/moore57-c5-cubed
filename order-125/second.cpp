// Independent check. State = two N x N tables of used pairs. Branch on an open consecutive pair (x,y) and write the full 5-cycle x,y,a,b,c.
// Symmetry: only "new names in order" (least unused symbol of its class), no canonical forms.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
using namespace std;
const int N=NN; int f,sym; bool U1[16][16],U2[16][16]; unsigned long long nodes,sols; int left_; long mod,res,ctr; int splitd;
struct St{int k0,k1;}; // named fixed symbols 0..k0-1, named others f..k1-1
typedef array<int,3> A;
static bool ok(int x,const St&s){return !sym||(x<f? x<s.k0 : x<s.k1);}
static bool named(int x,St&s){ if(!sym||ok(x,s))return true; if(x<f&&x==s.k0){s.k0++;return true;} if(x>=f&&x==s.k1){s.k1++;return true;} return false;}
static unsigned R1[16],C1[16],R2[16],C2[16]; // same information as bit masks, kept by put()
static unsigned allowed(const St&s){ if(!sym)return (1u<<N)-1; unsigned m=((1u<<s.k0)-1)|(((1u<<s.k1)-1)&~((1u<<f)-1)); if(s.k0<f)m|=1u<<s.k0; if(s.k1<N)m|=1u<<s.k1; return m; }
static int comps(int x,int y,const St&s0,int cap,vector<A>*out){ int c=0;
  for(unsigned ma=allowed(s0)&~(R1[y]|R2[x]);ma;ma&=ma-1){ int a=__builtin_ctz(ma); if(x==y&&y==a)continue; St s=s0; named(a,s);
    for(unsigned mb=allowed(s)&~(R1[a]|R2[y]|C2[x]);mb;mb&=mb-1){ int b=__builtin_ctz(mb); St t=s; named(b,t);
      for(unsigned me=allowed(t)&~(R1[b]|C1[x]|R2[a]|C2[y]);me;me&=me-1){ int e=__builtin_ctz(me);
        int v[5]={x,y,a,b,e}; bool g=true;
        if(__builtin_popcount(1u<<x|1u<<y|1u<<a|1u<<b|1u<<e)<5) for(int i=0;i<5&&g;i++)for(int j=0;j<i&&g;j++) if(v[i]==v[j]&&(v[(i+1)%5]==v[(j+1)%5]||v[(i+2)%5]==v[(j+2)%5]))g=false;
        if(!g)continue; if(out)out->push_back({a,b,e}); if(++c>=cap)return c; } } } return c; }
static void put(int*v,bool w){for(int i=0;i<5;i++){U1[v[i]][v[(i+1)%5]]=w;U2[v[i]][v[(i+2)%5]]=w; int p=v[i],q=v[(i+1)%5],r=v[(i+2)%5]; if(w){R1[p]|=1u<<q;C1[q]|=1u<<p;R2[p]|=1u<<r;C2[r]|=1u<<p;}else{R1[p]&=~(1u<<q);C1[q]&=~(1u<<p);R2[p]&=~(1u<<r);C2[r]&=~(1u<<p);}}}
void go(int d,St s){ if(d==splitd){ if((ctr++)%mod!=res)return; } nodes++; if(!left_){sols++; if(sols<4)printf("SOL found\n"); return;}
  int best=1<<30,bx=-1,by=-1;
  for(int x=0;x<N;x++)if(ok(x,s))for(int y=0;y<N;y++)if(ok(y,s)&&!U1[x][y]){int c=comps(x,y,s,best,nullptr); if(c<best){best=c;bx=x;by=y;if(!c)return;}}
  if(bx<0){ // named pairs all used: bring in the next name
    if(s.k1<N){s.k1++;} else if(s.k0<f){s.k0++;} else return; nodes--; if(d==splitd){ctr--; ctr=ctr; /*recount guard*/ long save=mod; mod=1; long r=res; res=0; go(d,s); mod=save;res=r; ctr=ctr; ctr++; return;} go(d,s); return; }
  vector<A> o; comps(bx,by,s,1<<30,&o); for(auto&q:o){ int v[5]={bx,by,q[0],q[1],q[2]}; St t=s; for(int i=2;i<5;i++)named(v[i],t); put(v,true);left_--; go(d+1,t); put(v,false);left_++; } }
int main(int c,char**v){ f=atoi(v[1]);sym=atoi(v[2]);mod=c>3?atol(v[3]):1;res=c>4?atol(v[4]):0;splitd=c>5?atoi(v[5]):-1; for(int i=0;i<f;i++){U1[i][i]=U2[i][i]=true;R1[i]|=1u<<i;C1[i]|=1u<<i;R2[i]|=1u<<i;C2[i]|=1u<<i;} left_=(N*N-f)/5; if((N*N-f)%5){puts("bad f");return 1;}
  St s; s.k0=0;s.k1=f; if(f>=2)s.k0=2; else if(f==1)s.k0=1; else s.k1=f+1; go(0,s); printf("n=%d f=%d nodes %llu sols %llu leaves-at-split %ld\n",N,f,nodes,sols,ctr); }
