// clean traces of M0 T M1 T^-1 on J = 0..JM cards, two piles, cells t11 t12 t21 t22.
// argv: JM K s1 s2 t11 t12 t21 t22, then K+1 weights for M0 pile 1, M0 pile 2, M1 pile 1, M1 pile 2
#include <quadmath.h>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
using namespace std; typedef __float128 Q;
// Q holds integers below 2^113, exact.  E is a value with a bound e for its error: every operation adds half a unit in the last
// place (2^-113, taken as 2^-112); e itself is a double, whose rounding is covered by the factor 1.01 at the end.
struct E{Q v;double e;E(Q x=0,double y=0):v(x),e(y){}};
const double U=0x1p-112; inline double mag(Q x){return fabs((double)x)*(1+1e-15);}
inline E operator+(E a,E b){Q v=a.v+b.v;return E(v,a.e+b.e+mag(v)*U);}
inline E operator-(E a,E b){Q v=a.v-b.v;return E(v,a.e+b.e+mag(v)*U);}
inline E operator*(E a,E b){Q v=a.v*b.v;return E(v,mag(a.v)*b.e+mag(b.v)*a.e+a.e*b.e+mag(v)*U);}
inline E operator/(E a,E b){if(b.e!=0)abort();Q v=a.v/b.v;return E(v,a.e/mag(b.v)*(1+1e-14)+mag(v)*U);}
inline E&operator+=(E&a,E b){return a=a+b;} inline E&operator-=(E&a,E b){return a=a-b;} inline E&operator*=(E&a,E b){return a=a*b;}
inline bool none(E a){return a.v==0&&a.e==0;}
Q whole(Q x){if(fabsq(x)>=0x1p112Q||x!=floorq(x))abort();return x;}
E number(const char*x){Q v=strtoflt128(x,0);return E(v,mag(v)*2*U);}
int JM,K; Q C[101][101],F[101];
Q ff(int n,int k){Q r=1;for(int i=0;i<k;i++)r*=n-i;return whole(r);}
struct S{int c,m,e,j;E n;};
// Z[l-summed][k1][a][state]: moves x -> u -> y inside one cell of size n, /j!: freeze l random places (weight v[l]) and mix the cell, x -> u;
// then K holds k1 random places of the cell, a cards sit in K and stay, the others leave their place u outside K for the pile
vector<E> cellmoves(int n,const vector<E>&v,int JM,int K){ int L=JM+1; long st=(long)L*L*L; vector<E> Z((K+1)*L*st);
 #pragma omp parallel for collapse(2) schedule(dynamic)
 for(int k=0;k<=K;k++)for(int cKL=0;cKL<=JM;cKL++){ if(k>n)continue; vector<E> z(L*st);
  for(int l=0;l<=K&&l<=n;l++)for(int g=max(cKL,k+l-n);g<=min(k,l);g++){ int nK=k-g,nL=l-g,nN=n-k-l+g; E p0=v[l]*C[k][g]*C[n-k][l-g]/C[n][l]*C[g][cKL]; if(none(p0))continue;
   for(int cK=0;cK+cKL<=JM&&cK<=nK;cK++)for(int cL=0;cL+cK+cKL<=JM&&cL<=nL;cL++)for(int cN=0;cN+cL+cK+cKL<=JM&&cN<=nN;cN++){ int c=cKL+cK+cL+cN; E p1=p0*whole(C[nK][cK]*C[nL][cL]*C[nN][cN]); int R=JM-c;
    for(int oK=0;oK<=R&&oK<=nK-cK;oK++)for(int oL=0;oK+oL<=R&&oL<=nL-cL;oL++)for(int oN=0;oK+oL+oN<=R&&oN<=nN-cN;oN++){ int o=oK+oL+oN; E p2=p1*whole(C[nK-cK][oK]*C[nL-cL][oL]*C[nN-cN][oN]);
     int fK=nK-cK-oK,fL=nL-cL-oL,fN=nN-cN-oN;
     for(int pL=0;pL+o<=R&&pL<=fL;pL++)for(int rK=0;rK+o<=R&&rK<=fK;rK++){ int xL=pL+oL,yK=rK+oK;
      for(int e=max(pL,rK);e+o<=R;e++){ int m=o+e; if(m==0&&e)continue; int xn=m-xL; if(xn<yK)continue; int bb=cN+xn-yK; if(bb>nN)continue; int aa=cK+yK; if(aa+bb>n-l)continue;
       Q ways=0; for(int pK=0;pK<=e-pL&&pK<=fK-rK;pK++){int pN=e-pL-pK; if(pN>fN)continue; Q w1=C[fK][rK]*C[fK-rK][pK]*C[fL][pL]*C[fN][pN]; Q w2=0; for(int rL=0;rL<=e-rK&&rL<=fL-pL;rL++){int rN=e-rK-rL; if(rN>fN-pN)continue; w2+=C[fL-pL][rL]*C[fN-pN][rN];} ways+=whole(w1*w2);}
       if(ways==0)continue; Q b=0; for(int hK=0;hK<=oK;hK++)for(int hL=0;hL<=oL;hL++)for(int hN=0;hN<=oN;hN++){int h=hK+hL+hN,x2=xn-hK-hN,y2=yK-hK,m2=m-h; if(x2<y2||x2<0)continue; b+=((h&1)?-1:1)*C[oK][hK]*C[oL][hL]*C[oN][hN]*ff(x2,y2)*F[m2-y2]; whole(b);}
       if(b==0)continue; z[(cKL+aa)*st+(c*L+m)*L+e]+=p2*E(whole(ways*b))*E(ff(nN,bb))/ff(n-l,aa+bb);
      }}}}}
  #pragma omp critical
  for(long i=0;i<L*st;i++)Z[k*L*st+i]+=z[i]; }
 return Z;}
int main(int a,char**v){ JM=atoi(v[1]);K=atoi(v[2]); int s[2]={atoi(v[3]),atoi(v[4])},t[4]; for(int i=0;i<4;i++)t[i]=atoi(v[5+i]);
 F[0]=1;for(int i=1;i<=100;i++)F[i]=F[i-1]*i; for(int n=0;n<=100;n++)for(int k=0;k<=100;k++)C[n][k]=k>n?0:(k==0?1:C[n-1][k-1]+C[n-1][k]);
 int L=JM+1; vector<E> W[4]; auto id=[&](const S&x,const S&y){return ((x.c+y.c)*L+x.m+y.m)*L+x.e+y.e;};
 for(int p=0;p<4;p++){int n=s[p%2]; W[p].assign(L*L*L,E()); for(int c=0;c<=JM;c++)for(int m=0;c+m<=JM;m++)for(int e=0;e<=m;e++){E z;int u=c+m+e; if(u<=n)
   for(int k=0;k<=K&&k<=n;k++){E w=number(v[9+p*(K+1)+k]); for(int f=0;f<=c&&f<=k;f++) if(k-f<=n-u&&n-k>=c+m-f) z+=w*C[c][f]*C[n-u][k-f]/C[n][k]/ff(n-k,c+m-f);} W[p][(c*L+m)*L+e]=z;}}
 vector<S> A[4]; for(int p=0;p<4;p++)for(int c=0;c<=JM;c++)for(int m=0;c+m<=JM;m++)for(int e=0;e<=m;e++){int j=c+m,i=m-e; if(j+e>t[p])continue;
   Q r=0;for(int h=0;h<=i;h++)r+=(h%2?-1:1)*C[i][h]*ff(m-h,i-h); E n=E(whole(ff(t[p],j)*C[j][c]*C[m][e]*ff(t[p]-j,e)*r))/F[j]; if(!none(n))A[p].push_back({c,m,e,j,n});}
 // argv continues: K+1 weights for each of the four cells: end phase M0 D
 bool end=a>9+4*(K+1); vector<vector<E>> G[2]; long st=(long)L*L*L;
 for(int p=0;p<2;p++){ auto&X=A[2*p],&Z=A[2*p+1]; G[p].assign(X.size(),vector<E>(Z.size())); vector<E> z[2],wk; for(int k=0;k<=K;k++)wk.push_back(number(v[9+p*(K+1)+k]));
  if(end)for(int q=0;q<2;q++){vector<E> d; for(int k=0;k<=K;k++)d.push_back(number(v[9+(4+2*p+q)*(K+1)+k])); z[q]=cellmoves(t[2*p+q],d,JM,K);}
  #pragma omp parallel for schedule(dynamic)
  for(int i=0;i<(int)X.size();i++)for(int o=0;o<(int)Z.size();o++){auto&x=X[i];auto&y=Z[o];int j=x.j+y.j; if(j>JM)continue; if(!end){G[p][i][o]=W[p][id(x,y)]*x.n*y.n;continue;}
    long sx=(x.c*L+x.m)*L+x.e,sy=(y.c*L+y.m)*L+y.e; E g; int n=s[p],t1=t[2*p],t2=t[2*p+1];
    for(int k1=0;k1<=K&&k1<=t1;k1++)for(int k2=0;k1+k2<=K&&k2<=t2;k2++){int k=k1+k2; E q=wk[k]*C[t1][k1]*C[t2][k2]/C[n][k]; E h;
     for(int a1=0;a1<=k1&&a1<=x.j;a1++){E u=z[0][(k1*L+a1)*st+sx]; if(none(u))continue; for(int a2=0;a2<=k2&&a2<=y.j;a2++){E w=z[1][(k2*L+a2)*st+sy]; if(!none(w)&&n-k>=j-a1-a2)h+=u*w/ff(n-k,j-a1-a2);}} g+=q*h;} G[p][i][o]=g;} }
 vector<E> tr(L);
 #pragma omp parallel
 {vector<E> g(L),X(L),Y(L);
 #pragma omp for schedule(dynamic)
 for(int i=0;i<(int)A[0].size();i++){auto&x=A[0][i]; for(auto&y:A[3]){int r=JM-x.j-y.j; if(r<0)continue; for(int j=0;j<=r;j++)X[j]=Y[j]=E();
   for(int o=0;o<(int)A[1].size();o++){auto&z=A[1][o];if(z.j<=r)X[z.j]+=G[0][i][o]*W[3][id(z,y)];}
   for(int o=0;o<(int)A[2].size();o++){auto&z=A[2][o];if(z.j<=r)Y[z.j]+=G[1][o][&y-&A[3][0]]*W[2][id(x,z)];}
   for(int j=0;j<=r;j++)for(int h=0;j+h<=r;h++)g[x.j+y.j+j+h]+=X[j]*Y[h];}}
 #pragma omp critical
 for(int j=0;j<=JM;j++)tr[j]+=g[j];}
 // each trace: value and error bound
 vector<E> q(L);for(int j=0;j<=JM;j++){q[j]=tr[j]*F[j];for(int i=0;i<j;i++)q[j]-=q[i]*C[j][i];char b[64];quadmath_snprintf(b,64,"%.30Qe",q[j].v);printf("%s %.3e ",b,q[j].e*1.01+mag(q[j].v)*1e-29);}puts("");}
