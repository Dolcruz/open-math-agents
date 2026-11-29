// Original independently run C++ enumeration; output path made portable at recovery.
#include <array>
#include <vector>
#include <map>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <string>
using namespace std;

bool commute(const array<array<int,3>,3>& a,const array<array<int,3>,3>& b){
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){
    int s=0,t=0;for(int k=0;k<3;k++){s+=a[i][k]*b[k][j];t+=b[i][k]*a[k][j];}
    if(s!=t)return false;
  }
  return true;
}
array<int,3> col(int x){return {x%3,x/3%3,x/9};}
struct Strip{array<int,7> cols;array<int,3> rows;unsigned long long code;};
int main(int argc,char** argv){
  string out=argc>1?argv[1]:".";
  vector<vector<int>> next(19683);
  int nedges=0,active=0;
  ofstream quad(out+"/a186564_quads.tsv");
  for(int s=0;s<19683;s++)for(int d=0;d<27;d++){
    array<array<int,3>,4> c={col(s%27),col(s/27%27),col(s/729),col(d)};
    array<array<int,3>,3>a,b;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){a[i][j]=c[j][i];b[i][j]=c[j+1][i];}
    if(commute(a,b)){next[s].push_back(d);nedges++;quad<<s<<'\t'<<d<<'\n';}
  }
  for(auto&v:next)active+=!v.empty();
  cerr<<"local edges="<<nedges<<" active sources="<<active<<'\n';
  vector<Strip> strips;
  array<int,7> cs;
  auto rec=[&](auto&& self,int len,int s)->void{
    if(len==7){
      Strip z;z.cols=cs;z.rows={0,0,0};z.code=0;
      unsigned long long p=1;int p3=1;
      for(int j=0;j<7;j++){auto c=col(cs[j]);for(int i=0;i<3;i++)z.rows[i]+=p3*c[i];p3*=3;z.code+=p*cs[j];p*=27;}
      strips.push_back(z);return;
    }
    for(int d:next[s]){cs[len]=d;self(self,len+1,s/27+729*d);}
  };
  for(int s=0;s<19683;s++){cs[0]=s%27;cs[1]=s/27%27;cs[2]=s/729;rec(rec,3,s);}
  sort(strips.begin(),strips.end(),[](auto&a,auto&b){return a.code<b.code;});
  cerr<<"strips="<<strips.size()<<'\n';
  map<pair<int,int>,vector<int>> starts;
  ofstream sf(out+"/a186564_strips.tsv");
  for(int s=0;s<(int)strips.size();s++){
    starts[{strips[s].rows[0],strips[s].rows[1]}].push_back(s);
    sf<<s<<'\t'<<strips[s].code<<'\t'<<strips[s].rows[0]<<'\t'<<strips[s].rows[1]<<'\t'<<strips[s].rows[2]<<'\n';
  }
  vector<vector<int>> trans(strips.size());
  ofstream ef(out+"/a186564_transitions.tsv");
  int m=0;
  for(int s=0;s<(int)strips.size();s++){
    auto&u=strips[s];
    for(int t:starts[{u.rows[1],u.rows[2]}]){
      auto&v=strips[t];bool ok=true;
      for(int j=0;j<5&&ok;j++){
        array<array<int,3>,3>a,b;
        for(int r=0;r<3;r++)for(int c=0;c<3;c++){a[r][c]=col(u.cols[j+c])[r];b[r][c]=col(v.cols[j+c])[r];}
        ok=commute(a,b);
      }
      if(ok){trans[s].push_back(t);m++;ef<<s<<'\t'<<t<<'\n';}
    }
  }
  cerr<<"vertical transitions="<<m<<'\n';
  vector<vector<long long>> vectors(21,vector<long long>(strips.size(),1));
  for(int k=1;k<21;k++)for(int s=0;s<(int)strips.size();s++){
    vectors[k][s]=0;for(int t:trans[s])vectors[k][s]+=vectors[k-1][t];
  }
  for(int k=0;k<21;k++){long long sum=0;int activev=0;for(auto x:vectors[k]){sum+=x;activev+=x!=0;}cerr<<k+1<<' '<<sum<<" active="<<activev<<'\n';}
  for(int k=7;k<21;k++){
    bool ok=true;int fails=0;
    for(int s=0;s<(int)strips.size();s++)if(vectors[k][s]!=2*vectors[k-1][s]-vectors[k-2][s]+2*vectors[k-3][s]-4*vectors[k-4][s]+2*vectors[k-5][s]+2*vectors[k-6][s]-2*vectors[k-7][s]){ok=false;fails++;}
    cerr<<"vector recurrence at "<<k<<" "<<ok<<" fails="<<fails<<'\n';
  }
}
