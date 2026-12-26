// clean traces of M0 T M1 T^-1 on J = 0..JM cards, two piles, cells t11 t12 t21 t22.
// argv: JM K s1 s2 t11 t12 t21 t22, then K+1 weights for M0 pile 1, M0 pile 2, M1 pile 1, M1 pile 2
#include <quadmath.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef __float128 Q;
int JM,K; Q C[101][101],F[101];
Q ff(int n,int k){Q r=1;for(int i=0;i<k;i++)r*=n-i;return r;}
struct S{int c,m,e,j;Q n;};
int main(int a,char**v){ JM=atoi(v[1]);K=atoi(v[2]); int s[2]={atoi(v[3]),atoi(v[4])},t[4]; for(int i=0;i<4;i++)t[i]=atoi(v[5+i]);
 F[0]=1;for(int i=1;i<=100;i++)F[i]=F[i-1]*i; for(int n=0;n<=100;n++)for(int k=0;k<=100;k++)C[n][k]=k>n?0:(k==0?1:C[n-1][k-1]+C[n-1][k]);
 int L=JM+1; vector<Q> W[4]; auto id=[&](const S&x,const S&y){return ((x.c+y.c)*L+x.m+y.m)*L+x.e+y.e;};
 for(int p=0;p<4;p++){int n=s[p%2]; W[p].assign(L*L*L,0); for(int c=0;c<=JM;c++)for(int m=0;c+m<=JM;m++)for(int e=0;e<=m;e++){Q z=0;int u=c+m+e; if(u<=n)
   for(int k=0;k<=K&&k<=n;k++){Q w=strtoflt128(v[9+p*(K+1)+k],0); for(int f=0;f<=c&&f<=k;f++) if(k-f<=n-u&&n-k>=c+m-f) z+=w*C[c][f]*C[n-u][k-f]/C[n][k]/ff(n-k,c+m-f);} W[p][(c*L+m)*L+e]=z;}}
 vector<S> A[4]; for(int p=0;p<4;p++)for(int c=0;c<=JM;c++)for(int m=0;c+m<=JM;m++)for(int e=0;e<=m;e++){int j=c+m,i=m-e; if(j+e>t[p])continue;
   Q r=0;for(int h=0;h<=i;h++)r+=(h%2?-1:1)*C[i][h]*ff(m-h,i-h); Q n=ff(t[p],j)*C[j][c]*C[m][e]*ff(t[p]-j,e)*r/F[j]; if(n!=0)A[p].push_back({c,m,e,j,n});}
 vector<Q> tr(L,0);
 #pragma omp parallel
 {vector<Q> g(L,0),X(L),Y(L);
 #pragma omp for schedule(dynamic)
 for(int i=0;i<(int)A[0].size();i++){auto&x=A[0][i]; for(auto&y:A[3]){int r=JM-x.j-y.j; if(r<0)continue; for(int j=0;j<=r;j++)X[j]=Y[j]=0;
   for(auto&z:A[1])if(z.j<=r)X[z.j]+=z.n*W[0][id(x,z)]*W[3][id(z,y)];
   for(auto&z:A[2])if(z.j<=r)Y[z.j]+=z.n*W[1][id(z,y)]*W[2][id(x,z)];
   Q p=x.n*y.n; for(int j=0;j<=r;j++)for(int h=0;j+h<=r;h++)g[x.j+y.j+j+h]+=p*X[j]*Y[h];}}
 #pragma omp critical
 for(int j=0;j<=JM;j++)tr[j]+=g[j];}
 vector<Q> q(L);for(int j=0;j<=JM;j++){q[j]=tr[j]*F[j];for(int i=0;i<j;i++)q[j]-=C[j][i]*q[i];char b[64];quadmath_snprintf(b,64,"%.15Qe",q[j]);printf("%s ",b);}puts("");}
