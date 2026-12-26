// clean traces of M0 T M1 T^-1 on J cards, two piles of 50, cells of 25. Input: Jmax K w0[0..K] w1[0..K] (decimal, quad).
// A tagged card stays (c), or moves (m); e of the moved ones go to places outside the tagged ones of the cell.
#include <quadmath.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>
using namespace std; typedef __float128 Q;
int JM,K; Q C[101][101],F[101]; vector<Q> w[2];
Q ff(int n,int k){Q r=1;for(int i=0;i<k;i++)r*=n-i;return r;}
struct S{int c,m,e;Q n;};
int main(int a,char**v){ JM=atoi(v[1]);K=atoi(v[2]); for(int t=0;t<2;t++)for(int i=0;i<=K;i++)w[t].push_back(strtoflt128(v[3+t*(K+1)+i],0));
 F[0]=1;for(int i=1;i<=100;i++)F[i]=F[i-1]*i; for(int n=0;n<=100;n++)for(int k=0;k<=100;k++)C[n][k]=k>n?0:(k==0?1:C[n-1][k-1]+C[n-1][k]);
 int L=JM+1; vector<Q> W[2]; // chance that a pile sends its tagged cards so, by (c,m,e)
 auto id=[&](int c,int m,int e){return (c*L+m)*L+e;};
 for(int t=0;t<2;t++){W[t].assign(L*L*L,0); for(int c=0;c<=JM;c++)for(int m=0;c+m<=JM;m++)for(int e=0;e<=m;e++){Q s=0; int u=c+m+e; if(u<=50)
   for(int k=0;k<=K;k++)for(int f=0;f<=c&&f<=k;f++){ if(k-f>50-u||50-k<c+m-f)continue; s+=w[t][k]*C[c][f]*C[50-u][k-f]/C[50][k]/ff(50-k,c+m-f);} W[t][id(c,m,e)]=s;}}
 vector<vector<S>> by(L); // cell states by number of cards; count over J! orderings is put in at the end
 for(int c=0;c<=JM;c++)for(int m=0;c+m<=JM;m++)for(int e=0;e<=m;e++){int j=c+m; if(j+e>25)continue; int i=m-e; // i of the m moved cards go to the m places of moved cards, none to its own
   Q r=0; for(int h=0;h<=i;h++) r+=(h%2?-1:1)*C[i][h]*ff(m-h,i-h);
   Q n=ff(25,j)*C[j][c]*C[m][e]*ff(25-j,e)*r/F[j]; if(n!=0)by[j].push_back({c,m,e,n});}
 vector<S> all; vector<int> J; for(int j=0;j<=JM;j++)for(auto&x:by[j]){all.push_back(x);J.push_back(j);}
 vector<Q> tr(L,0);
 #pragma omp parallel
 { vector<Q> t(L,0);
 #pragma omp for schedule(dynamic)
 for(int i=0;i<(int)all.size();i++){auto&x=all[i]; for(int k=0;k<(int)all.size()&&J[i]+J[k]<=JM;k++){auto&y=all[k]; int s2=J[i]+J[k];
   Q p=x.n*y.n*W[0][id(x.c+y.c,x.m+y.m,x.e+y.e)];
   for(int l=0;l<(int)all.size()&&s2+J[l]<=JM;l++){auto&z=all[l]; int s3=s2+J[l]; Q q=p*z.n*W[1][id(x.c+z.c,x.m+z.m,x.e+z.e)];
    for(int o=0;o<(int)all.size()&&s3+J[o]<=JM;o++){auto&u=all[o]; t[s3+J[o]]+=q*u.n*W[0][id(z.c+u.c,z.m+u.m,z.e+u.e)]*W[1][id(y.c+u.c,y.m+u.m,y.e+u.e)];}}}}
 #pragma omp critical
 for(int j=0;j<=JM;j++)tr[j]+=t[j]; }
 vector<Q> q(L); for(int j=0;j<=JM;j++){q[j]=tr[j]*F[j]; for(int i=0;i<j;i++)q[j]-=C[j][i]*q[i]; char b[64];quadmath_snprintf(b,64,"%.15Qe",q[j]);printf("%s ",b);} puts("");}
