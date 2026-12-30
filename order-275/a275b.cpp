#include <bits/stdc++.h>
using namespace std; int me,tot,cap; int t[4][10],M[10][10]; long cnt=0,nodes=0; FILE*f; int sub[10][11];
typedef vector<array<int,4>> TT; 
void row(int i);
void ent(int i,int j,int S,int Q,const int*L,const int*D){ // D[k]: remaining inner prod with row k<i
 if(S<0||Q<0)return; nodes++; int n=10-j;
 for(int l=0;l<4;l++){if(L[l]<0)return;}
 for(int k=0;k<i;k++){ if(D[k]<0||D[k]*D[k]>Q*sub[k][j]&&j>i)return; }
 if(j==10){ if(S||Q||L[0]||L[1]||L[2]||L[3])return; for(int k=0;k<i;k++)if(D[k])return; sub[i][10]=0;for(int l=9;l>=0;l--)sub[i][l]=sub[i][l+1]+M[i][l]*M[i][l]; row(i+1);return;}
 if(j!=i&&S*S>Q*n)return;
 for(int v=0;v<=S&&v*v<=Q;v++){ if(i==j&&(v&1))continue; bool same=i==0&&j>=2; if(same)for(int l=0;l<4;l++)if(t[l][j]!=t[l][j-1])same=false; if(same&&v>M[0][j-1])break;
  M[i][j]=M[j][i]=v; int K[4],E[10];for(int l=0;l<4;l++)K[l]=L[l]-t[l][j]*v; for(int k=0;k<i;k++)E[k]=D[k]-v*M[k][j]; ent(i,j+1,S-v,Q-v*v-(i==j?v:0),K,E);} }
void row(int i){ if(i==10){cnt++;for(int l=0;l<4;l++)for(int j=0;j<10;j++)fprintf(f,"%d ",t[l][j]);for(int p=0;p<10;p++)for(int q=p;q<10;q++)fprintf(f,"%d ",M[p][q]);fputc('\n',f);return;}
 int S=52,Q=306,L[4],D[10];for(int l=0;l<4;l++){S-=t[l][i];Q-=5*t[l][i]*t[l][i];L[l]=50-3*t[l][i];}
 for(int k=0;k<i;k++){D[k]=250-M[i][k];for(int l=0;l<4;l++)D[k]-=5*t[l][i]*t[l][k];for(int j=0;j<i;j++)D[k]-=M[i][j]*M[k][j];}
 for(int j=0;j<i;j++){S-=M[i][j];Q-=M[i][j]*M[i][j];for(int l=0;l<4;l++)L[l]-=t[l][j]*M[i][j];} ent(i,i,S,Q,L,D);}
set<TT> cls;
void rec(int l,int j,int S,int Q,int*D){
 if(S<0||Q<0)return; if(j==10){ if(S||Q)return; for(int k=0;k<l;k++)if(D[k])return; if(l==3){ TT best;int p[4]={0,1,2,3};do{TT c(10);for(int b=0;b<10;b++)for(int a=0;a<4;a++)c[b][a]=t[p[a]][b];sort(c.rbegin(),c.rend());if(best.empty()||c>best)best=c;}while(next_permutation(p,p+4));cls.insert(best);return;}
  int E[4]={10,10,10,10}; rec(l+1,0,10,20,E);return;}
 for(int v=0;v<=S&&v*v<=Q;v++){ bool same=j>0; for(int k=0;k<l&&same;k++)if(t[k][j]!=t[k][j-1])same=false; if(same&&v>t[l][j-1])break;
  t[l][j]=v; int E[4]={D[0],D[1],D[2],D[3]};bool ok=true;for(int k=0;k<l;k++){E[k]-=v*t[k][j];if(E[k]<0)ok=false;} if(ok)rec(l,j+1,S-v,Q-v*v,E);} }
int main(int n,char**v){me=atoi(v[1]);tot=atoi(v[2]);setvbuf(stdout,0,_IOLBF,0);f=fopen((string("a275_")+v[1]+".txt").c_str(),"w");int E[4]={10,10,10,10};rec(0,0,10,20,E); if(!me)printf("classes %zu\n",cls.size()); int id=0; for(auto&c:cls){ if(id++%tot!=me)continue; for(int b=0;b<10;b++)for(int a=0;a<4;a++)t[a][b]=c[b][a]; long c0=cnt;row(0);printf("%d sols %ld nodes %ld\n",id-1,cnt-c0,nodes);fflush(f);} printf("DONE %ld\n",cnt);fclose(f);}
