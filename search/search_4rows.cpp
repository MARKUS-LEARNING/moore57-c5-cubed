// signed difference rows: 20 columns, each row gives (side s in{0,1}, value v in Z5); for any two rows and sides (a,b) the 5 columns with those sides have all-different value differences
// rows 1,2 normalised: column (s1,s2,v2), v1=0. Row 3: all solutions up to symmetry; then row 4, row 5.
#include <bits/stdc++.h>
using namespace std; typedef array<char,20> Row; // s*5+v
int S1(int c){return c/10;} int S2(int c){return c/5%2;} int V2(int c){return c%5;} int col(int a,int b,int v){return a*10+b*5+((v%5)+5)%5;}
struct Srch{ vector<Row> prev; vector<Row> out; Row cur; bool used[5][2][2][5]; bool norm; long lim=-1;
 void go(int c,bool n0,bool n1){ if(c==20){out.push_back(cur);return;}
  for(int s=0;s<2;s++){ if(c==0&&s==1)break; bool first=s?!n1:!n0; for(int v=0;v<5;v++){ if(first&&v)break; int k; int K=prev.size();
    for(k=0;k<K;k++)if(used[k][prev[k][c]/5][s][(v-prev[k][c]%5+5)%5])break; if(k<K)continue;
    for(k=0;k<K;k++)used[k][prev[k][c]/5][s][(v-prev[k][c]%5+5)%5]=true; cur[c]=s*5+v; go(c+1,n0||!s,n1||s); for(k=0;k<K;k++)used[k][prev[k][c]/5][s][(v-prev[k][c]%5+5)%5]=false; } } }
 void run(vector<Row> p){prev=p;out.clear();memset(used,0,sizeof used);go(0,false,false);} };
Row nrm(const Row&r){ // own side shifts and side swap
 int f=r[0]/5; int sh[2]={-1,-1}; Row o; for(int c=0;c<20;c++){int s=r[c]/5,v=r[c]%5; if(sh[s]<0)sh[s]=v; o[c]=(s^f)*5+(v-sh[s]+5)%5;} return o;}
int main(int n,char**a){ int me=atoi(a[1]),tot=atoi(a[2]); Row r1,r2; for(int c=0;c<20;c++){r1[c]=S1(c)*5;r2[c]=S2(c)*5+V2(c);}
 Srch s; s.run({r1,r2}); auto R3=s.out; if(!me)printf("row3 %zu\n",R3.size()); map<Row,int> ix; for(auto&r:R3)ix[r]=-1; vector<Row> rep; 
 for(auto&r0:R3)if(ix[r0]<0){ rep.push_back(r0); vector<Row> st{r0}; ix[r0]=rep.size(); while(st.size()){Row r=st.back();st.pop_back(); 
   for(int g=0;g<6;g++){Row q; for(int c=0;c<20;c++){int s1=S1(c),s2=S2(c),v2=V2(c),s3=r[c]/5,v3=r[c]%5,d; 
      if(g==0)d=col(1-s1,s2,v2); else if(g==1)d=col(s1,1-s2,v2); else if(g==2)d=col(s1,s2,v2+(s2==0)); else if(g==3){d=col(s1,s2,v2+(s1==0));v3=(v3+(s1==0))%5;} else if(g==4){d=col(s1,s2,2*v2);v3=2*v3%5;} else {d=col(s2,s1,-v2);v3=(v3-v2+5)%5;}
      q[d]=s3*5+v3;} q=nrm(q); auto it=ix.find(q); if(it==ix.end()){puts("closure failure");return 1;} if(it->second<0){it->second=rep.size();st.push_back(q);} } } }
 if(!me)printf("row3 classes %zu\n",rep.size()); fflush(stdout); long n4=0,n5=0; 
 for(size_t i=0;i<rep.size();i++)if((int)(i%tot)==me){ s.run({r1,r2,rep[i]}); auto R4=s.out; n4+=R4.size(); for(auto&q:R4){ printf("R4 "); for(auto&w:{rep[i],q}){for(char x:w)printf("%d",(int)x);printf(" ");} Srch t; t.run({r1,r2,rep[i],q}); n5+=t.out.size(); printf("ext %zu\n",t.out.size()); } fflush(stdout);}
 printf("END row4 %ld row5 %ld\n",n4,n5);}
