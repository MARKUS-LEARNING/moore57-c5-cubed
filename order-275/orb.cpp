// orbit matrices for G=5^{1+2}:C3, orbits T1,T2 (125), O1..O8 (375)
#include <bits/stdc++.h>
using namespace std; int a,b,c; int t1[8],t2[8],M[8][8]; long cnt=0; set<vector<int>> seen; map<vector<int>,long> bycase;
int rowsum[8],rowsq[8],l1[8],l2[8];
void out(){ cnt++; vector<int> v={a,b,c}; for(int i=0;i<8;i++)v.push_back(t1[i]);for(int i=0;i<8;i++)v.push_back(t2[i]); bycase[v]++;
 printf("%d %d %d |",a,b,c);for(int i=0;i<8;i++)printf(" %d",t1[i]);printf(" |");for(int i=0;i<8;i++)printf(" %d",t2[i]);printf(" |");for(int i=0;i<8;i++)for(int j=i;j<8;j++)printf(" %d",M[i][j]);puts("");}
void row(int i);
// fill row i entries j>=i
void ent(int i,int j,int s,int q,int x,int y){ // remaining sum, sq, lin1, lin2
 if(s<0||q<0||x<0||y<0)return;
 if(j==8){ if(s||q||x||y)return; // inner products with previous rows
  for(int k=0;k<i;k++){int d=0;for(int l=0;l<8;l++)d+=M[i][l]*M[k][l]; if(d+M[i][k]+3*t1[i]*t1[k]+3*t2[i]*t2[k]!=375)return;}
  row(i+1);return;}
 int n=8-j; if((long)s*s>(long)q*n+ (j==i?0:0) && j!=i)return;
 for(int v=0;v<=s&&v*v<=q;v++){ if(j==i&&(v&1))continue; 
  // symmetry: identical (t1,t2) columns -> order first row
  if(i==0&&j>=2&&t1[j]==t1[j-1]&&t2[j]==t2[j-1]&&v>M[0][j-1])break;
  M[i][j]=M[j][i]=v; ent(i,j+1,s-v,q-v*v-(j==i?v:0),x-t1[j]*v,y-t2[j]*v);} }
void row(int i){ if(i==8){out();return;}
 int s=57-t1[i]-t2[i],q=431-3*t1[i]*t1[i]-3*t2[i]*t2[i];
 int x=125-(3+3*a)*t1[i]-(1+3*b)*t2[i], y=125-(3+3*c)*t2[i]-(1+3*b)*t1[i];
 for(int j=0;j<i;j++){int v=M[i][j];s-=v;q-=v*v;x-=t1[j]*v;y-=t2[j]*v;}
 ent(i,i,s,q,x,y);}
int main(){ for(a=0;a<5;a++)for(b=0;b<5;b++)for(c=0;c<=a;c++){
 int s1=18-a-b,s2=18-b-c; int A=181-(2+3*a)*(2+3*a)-(1+3*b)*(1+3*b)-2-3*a, C=181-(2+3*c)*(2+3*c)-(1+3*b)*(1+3*b)-2-3*c, X=125-(2+3*a)*(1+3*b)-(1+3*b)*(2+3*c)-1-3*b;
 if(A<0||C<0||X<0||A%3||C%3||X%3)continue;A/=3;C/=3;X/=3;
 function<void(int,int,int,int,int,int)> rec=[&](int i,int s,int q,int S,int Q,int x){ if(s<0||q<0||S<0||Q<0||x<0)return;
  if(i==8){ if(s||q||S||Q||x)return; long c0=cnt; row(0); fprintf(stderr,"abc %d%d%d t1",a,b,c);for(int k=0;k<8;k++)fprintf(stderr," %d",t1[k]);fprintf(stderr," t2");for(int k=0;k<8;k++)fprintf(stderr," %d",t2[k]);fprintf(stderr," -> %ld\n",cnt-c0);return;}
  for(int u=0;u<=(i?t1[i-1]:s);u++)for(int v=0;v<=((i&&u==t1[i-1])?t2[i-1]:S);v++){t1[i]=u;t2[i]=v;rec(i+1,s-u,q-u*u,S-v,Q-v*v,x-u*v);} };
 rec(0,s1,A,s2,C,X);}
 fprintf(stderr,"total %ld\n",cnt);}
