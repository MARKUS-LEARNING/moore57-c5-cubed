#include <bits/stdc++.h>
using namespace std; typedef array<array<char,10>,5> D;
string canon(D d){ // regauge columns so row0=0, sort columns
 array<array<char,4>,10> c;for(int j=0;j<10;j++)for(int m=1;m<5;m++)c[j][m-1]='0'+(d[m][j]-d[0][j]+5)%5; sort(c.begin(),c.end()); string s(40,'0');for(int m=0;m<4;m++)for(int j=0;j<10;j++)s[m*10+j]=c[j][m];return s;}
int main(){ifstream f("dm.txt");string l;unordered_map<string,int> ix;vector<string> v;while(getline(f,l)){ix[l]=-1;v.push_back(l);} int n=0;ofstream o("rep.txt"),oc("clsid.txt");
 for(auto&s:v)if(ix[s]<0){ vector<string> st{s};ix[s]=n;long sz=0; while(!st.empty()){string t=st.back();st.pop_back();sz++; D d;for(int j=0;j<10;j++){d[0][j]=0;for(int m=1;m<5;m++)d[m][j]=t[(m-1)*10+j]-'0';}
   auto push=[&](D q){string c=canon(q);auto it=ix.find(c);if(it==ix.end()){puts("missing");exit(1);} if(it->second<0){it->second=n;st.push_back(c);}};
   for(int m=0;m<4;m++){D q=d;swap(q[m],q[m+1]);push(q);} {D q=d;for(auto&r:q)for(auto&x:r)x=x*2%5;push(q);} for(int m=1;m<5;m++){D q=d;for(auto&x:q[m])x=(x+1)%5;push(q);} }
  o<<s<<"\n";printf("class %d size %ld\n",n,sz);n++;}
 for(auto&s:v)oc<<ix[s]<<"\n";}
