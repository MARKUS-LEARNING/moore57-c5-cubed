#include <bits/stdc++.h>
using namespace std; typedef bitset<200> B; int R[3][20]; B item[80], K[200]; vector<int> dig; long sols,nodes; int NI;
int slot(int k,int c,int x){return 20+20*k+(R[k][c]/5)*10+(x/5)*5+((x%5-R[k][c]%5+5)%5);}
void setup(const string&l){int nr=l.empty()?2:3;NI=20+20*nr;for(int c=0;c<20;c++){R[0][c]=c/10*5;R[1][c]=(c/5%2)*5+c%5;if(nr>2)R[2][c]=l[c]-'0';}
 for(auto&i:item)i.reset();for(int o=0;o<200;o++){item[o/10][o]=1;for(int k=0;k<nr;k++)item[slot(k,o/10,o%10)][o]=1;}
 for(int o=0;o<200;o++){K[o].reset();for(int j=0;j<NI;j++)if(item[j][o])K[o]|=item[j];K[o][o]=0;}}
function<void(B)> leaf; int chunkDepth=-1; function<void(B)> chunk;
void go(B A,int d){nodes++;int bj=-1,bn=999;for(int j=0;j<NI;j++){B S=A&item[j];int n=S.count();if(n==1){int o=S._Find_first();if((A&K[o]).none())continue;}if(n<bn){bn=n;bj=j;}}
 if(bj<0){dig.push_back(127);leaf(A);return;}
 if(d==chunkDepth&&bn){dig.push_back(127);chunk(A);return;}
 dig.push_back(bj);if(!bn)return;B S=A&item[bj];for(int o=199;o>=0;o--)if(S[o])go(A&~K[o],bn>1?d+1:d);}
B start(int k){B A;for(int c=0;c<20;c++)for(int x=0;x<10;x++)A[10*c+x]= c==0?x==0:c<k?x<5:c==k?x==5:1;return A;}
string hexmask(B b){string s="0x";for(int i=196;i>=0;i-=4){int v=0;for(int k=0;k<4;k++)v|=b[i+k]<<k;s+="0123456789abcdef"[v];}return s;}
string stream(vector<int>&dig){vector<int>b;for(int d:dig)for(int k=0;k<7;k++)b.push_back(d>>k&1);b.push_back(1);while(b.size()%4)b.push_back(0);string s;for(int i=(int)b.size()-4;i>=0;i-=4)s+="0123456789abcdef"[b[i]|b[i+1]<<1|b[i+2]<<2|b[i+3]<<3];return "0x"+s;}
void roots3(){B A;A.set();for(int x=0;x<10;x++){A[x]=x==0;A[10+x]=x<5;A[50+x]=x==5;A[100+x]=x>=5;}go(A,0);}
void roots(){for(int k=1;k<20;k++){B A=start(k);go(A,0);}}
int SG[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
int main(){ setup(""); vector<string> L; map<string,int> id; leaf=[&](B A){string s;for(int c=0;c<20;c++)for(int x=0;x<10;x++)if(A[10*c+x])s+='0'+x;L.push_back(s);};
 roots3(); fprintf(stderr,"row3 nodes %ld leaves %zu\n",nodes,L.size()); for(size_t i=0;i<L.size();i++)id[L[i]]=i;
 vector<int> rep(L.size(),-1); vector<array<int,11>> par(L.size()); vector<int> reps;vector<string> repS;
 // BFS-free: for each unassigned r: becomes rep; enumerate all images of rep -> but need params from r to rep, so search from r: instead compute min image
 vector<string> best(L.size());
 #pragma omp parallel for schedule(dynamic)
 for(size_t i=0;i<L.size();i++){const string&l=L[i];string b="~";array<int,11>bp{};
  for(int sg=0;sg<6;sg++)for(int m=1;m<5;m++)for(int f=0;f<8;f++)for(int t11=0;t11<5;t11++)for(int t20=0;t20<5;t20++)for(int t21=0;t21<5;t21++){
   char g[20],e_[20]; char out[21];out[20]=0; int t1[2]={0,t11},t2[2]={t20,t21};
   for(int c=0;c<20;c++){int y[3]={c/10*5,(c/5%2)*5+c%5,l[c]-'0'};int p=y[SG[sg][0]],q=y[SG[sg][1]],r=y[SG[sg][2]];
     int a=(m*(p%5)+t1[p/5])%5,as=(p/5)^(f&1);int bb=(m*(q%5)+t2[q/5])%5,bs=(q/5)^(f>>1&1);int e=10*as+5*bs+(bb-a+5)%5; int rs=(r/5)^(f>>2&1),rv=(m*(r%5)-a+5)%5; out[e]=rs*5+rv; }
   // t3: side0 of original r => normalise
   if(out[0]>=5)continue; int s0=out[0]%5,s1=-1;for(int c=0;c<20;c++)if(out[c]>=5){s1=out[c]%5;break;}
   for(int c=0;c<20;c++)out[c]='0'+(out[c]>=5?5+(out[c]-5-s1+5)%5:(out[c]-s0+5)%5);
   string o(out,20); if(o<b){b=o;int f3=f>>2&1;int t3[2];t3[0^f3]=(5-s0)%5;t3[1^f3]=(5-s1)%5;bp={0,0,sg,m,f,0,t11,t20,t21,t3[0],t3[1]};}
  } best[i]=b;par[i]=bp;}
 map<string,int> rid; for(auto&b:best)if(!rid.count(b)){int k=rid.size();rid[b]=k;reps.push_back(0);repS.push_back(b);}
 fprintf(stderr,"reps %zu\n",reps.size());
 for(size_t i=0;i<L.size();i++){int k=rid[best[i]];par[i][0]=k%128;par[i][1]=k/128;}
 // row3 stream, chunked
 ofstream o3("row3.txt"),o4("row4.txt"),orp("reps.txt");
 dig.clear();nodes=0;int cur=0;leaf=[&](B A){string s;for(int c=0;c<20;c++)for(int x=0;x<10;x++)if(A[10*c+x])s+='0'+x;for(int d:par[id.at(s)])dig.push_back(d);};
 vector<vector<int>> ch;vector<B> cA; chunkDepth=4; chunk=[&](B A){vector<int> sv;swap(sv,dig);int cd=chunkDepth;chunkDepth=-1;go(A,0);chunkDepth=cd;ch.push_back(dig);cA.push_back(A);swap(sv,dig);int i=ch.size()-1;dig.push_back(i%128);dig.push_back(i/128);};
 // in top level a true leaf cannot occur above chunk depth
 roots3(); size_t mx=0;for(auto&c:ch)mx=max(mx,c.size()); fprintf(stderr,"top %zu chunks %zu maxchunk %zu\n",dig.size(),ch.size(),mx);
 o3<<stream(dig)<<"\n";for(size_t i=0;i<ch.size();i++)o3<<hexmask(cA[i])<<" "<<stream(ch[i])<<"\n";
 chunkDepth=-1; leaf=[&](B){sols++;}; long tot=0; for(string l:repS){setup(l);dig.clear();roots();tot+=dig.size();string h=l;reverse(h.begin(),h.end());orp<<"0x"<<h<<"\n";o4<<stream(dig)<<"\n";}
 fprintf(stderr,"row4 nodes %ld sols %ld\n",tot,sols);}
