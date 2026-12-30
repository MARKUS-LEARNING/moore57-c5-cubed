// 5x10 matrices over Z5, rows pairwise differences hit each value twice; row0=0,row1=0011223344; columns lex sorted
#include <bits/stdc++.h>
using namespace std; int e[5][10]; long cnt=0; long c3=0,c4=0;
void rec(int r,int j,int (*u)[5]){ // u[k][d] usage
 if(r==5){cnt++; for(int a=1;a<5;a++)for(int b=0;b<10;b++)putchar('0'+e[a][b]);putchar('\n');return;}
 if(j==10){ if(r==2)c3++; if(r==3)c4++; int w[5][5]={}; rec(r+1,0,w);return;}
 bool same=j>0; for(int k=0;k<r&&same;k++)if(e[k][j]!=e[k][j-1])same=false;
 for(int v=0;v<5;v++){ if(same&&v<e[r][j-1])continue; bool ok=true; for(int k=0;k<r;k++)if(u[k][(v-e[k][j]+5)%5]>=2){ok=false;break;} if(!ok)continue;
  for(int k=0;k<r;k++)u[k][(v-e[k][j]+5)%5]++; e[r][j]=v; rec(r,j+1,u); for(int k=0;k<r;k++)u[k][(v-e[k][j]+5)%5]--; } }
int main(){int w[5][5]={}; rec(1,0,w); fprintf(stderr,"3rows %ld 4rows %ld 5rows %ld\n",c3,c4,cnt);}
