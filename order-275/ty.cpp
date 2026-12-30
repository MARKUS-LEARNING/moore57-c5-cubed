#include <bits/stdc++.h>
using namespace std; typedef array<int,5> R; 
static R mul(const R&a,const R&b){R c{};for(int i=0;i<5;i++)if(a[i])for(int j=0;j<5;j++)c[(i+j)%5]+=a[i]*b[j];return c;}
static R conjr(const R&a){return {a[0],a[4],a[3],a[2],a[1]};}
static bool div(const R&a,int m){for(int i=0;i<4;i++)if((a[i]-a[4])%m)return false;return true;}
int e[5][10]; int y[10][5]; int u[5][5]; vector<array<array<char,5>,10>> sol; int inv5[5]={0,1,3,2,4};
R H[9][9];
void rec(int j,int k,int left,bool dbl){ // cell (j,k)
 if(j==10){ if(!left&&dbl){array<array<char,5>,10> a;for(int p=0;p<10;p++)for(int q=0;q<5;q++)a[p][q]=y[p][q];sol.push_back(a);}return;}
 if(k==5){ // prune: after column j, max remaining per constraint
   // each (m,s): remaining columns 9-j may each give up to 1 (or 2 once)
   rec(j+1,0,left,dbl);return;}
 rec(j,k+1,left,dbl);
 for(int v=1;v<=(dbl?1:2)&&v<=left;v++){ bool ok=true;for(int m=0;m<5;m++)if(u[m][(k-e[m][j]+5)%5]+v>2)ok=false; if(!ok)break;
  for(int m=0;m<5;m++)u[m][(k-e[m][j]+5)%5]+=v; y[j][k]=v; rec(j,k+1,left-v,dbl||v==2); y[j][k]=0; for(int m=0;m<5;m++)u[m][(k-e[m][j]+5)%5]-=v;}
}
int main(int n,char**av){int me=atoi(av[1]),tot=atoi(av[2]);long lim=atol(av[3]);
 for(int m=0;m<5;m++){H[m][(m+2)%5][0]=1;H[m][(m+3)%5][0]=1;for(int h=1;h<5;h++){int k=m*inv5[h]%5;H[m][4+h][(5-k)%5]=1;H[4+h][m][k]=1;}}
 for(int h=1;h<5;h++){H[4+h][4+h][inv5[h]]=1;H[4+h][4+h][(5-inv5[h])%5]=1;}
 for(int a=0;a<9;a++)for(int b=0;b<9;b++){R s=H[a][b];if(a==b)s[0]-=6;for(int k=0;k<9;k++){R z=mul(H[a][k],H[k][b]);for(int i=0;i<5;i++)s[i]+=z[i];} for(int i=1;i<5;i++)if(s[i]!=s[0]){puts("H bad");return 1;}}
 ifstream f("dm.txt");string l;long id=0,ns=0,q4=0,done=0,good=0;long hist[8]={};
 while(getline(f,l)){ if(id++%tot!=me)continue; if(done++>=lim)break; for(int m=1;m<5;m++)for(int j=0;j<10;j++)e[m][j]=l[(m-1)*10+j]-'0';
  sol.clear(); rec(0,0,10,false); ns+=sol.size(); int S=sol.size(); if(S<20)continue;
  // shift-canonical orbits
  vector<int> rep;map<array<array<char,5>,10>,int> ix;for(int i=0;i<S;i++)ix[sol[i]]=i; vector<char> seen(S,0); vector<array<int,5>> orb;
  for(int i=0;i<S;i++)if(!seen[i]){array<int,5> o;auto a=sol[i];for(int s=0;s<5;s++){o[s]=ix.at(a);seen[o[s]]=1;auto b=a;for(int j=0;j<10;j++)for(int k=0;k<5;k++)b[j][(k+1)%5]=a[j][k];a=b;}orb.push_back(o);}
  int K=orb.size(); vector<vector<char>> ad(K,vector<char>(K,0));
  for(int a=0;a<K;a++)for(int b=a+1;b<K;b++){bool ok=true;for(int s=0;s<5&&ok;s++){int d=0;auto&A=sol[orb[a][0]];auto&B=sol[orb[b][s]];for(int j=0;j<10;j++)for(int k=0;k<5;k++)d+=A[j][k]*B[j][k];ok=d==2;}ad[a][b]=ad[b][a]=ok;}
  for(int a=0;a<K;a++)for(int b=a+1;b<K;b++)if(ad[a][b])for(int c=b+1;c<K;c++)if(ad[a][c]&&ad[b][c])for(int d=c+1;d<K;d++)if(ad[a][d]&&ad[b][d]&&ad[c][d]){ q4++;
   int p[4]={a,b,c,d}; do{ // assignment to h, shifts 5^4 ; 
    for(int sh=0;sh<625;sh++){ int s[4]={sh%5,sh/5%5,sh/25%5,sh/125}; R X[9][10]; for(int m=0;m<5;m++)for(int j=0;j<10;j++){X[m][j]=R{};X[m][j][e[m][j]]=1;} for(int h=0;h<4;h++){auto&A=sol[orb[p[h]][s[h]]];for(int j=0;j<10;j++)for(int k=0;k<5;k++)X[5+h][j][k]=A[j][k];}
     for(int lam:{7,-8}){ bool ok=true; for(int i=0;i<10&&ok;i++)for(int j=i;j<10&&ok;j++){ R t{}; if(i==j)t[0]=10*lam; for(int a1=0;a1<9;a1++){R xc=conjr(X[a1][i]);for(int b1=0;b1<9;b1++){R w=H[a1][b1];if(a1==b1)w[0]+=1+lam; bool z=true;for(int q:w)if(q)z=false;if(z)continue; R r=mul(mul(xc,w),X[b1][j]);for(int q=0;q<5;q++)t[q]-=r[q];}} if(!div(t,10))ok=false;}
      if(ok){good++; printf("GOOD %s lam %d :",l.c_str(),lam);for(int h=0;h<4;h++){for(int j=0;j<10;j++)for(int k=0;k<5;k++)putchar('0'+X[5+h][j][k]);putchar(' ');}puts("");}}}
   }while(next_permutation(p,p+4)); }
 }
 printf("END done %ld ysols %ld quads %ld good %ld\n",done,ns,q4,good);}
