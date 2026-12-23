/* Peak-optimal resident traversal, using exactly H+m cells at all times.
   The address oracle checks each individual merge. All destination
   positions refer to the same register array, including the running value.
   The small-parameter branch uses the single fixed future root when m=1.
   Compile with cc -std=c11 -O2 -Wall -Wextra -pedantic packed.c -o packed */
#ifdef TINY_CRT
extern int printf(const char *, ...);
extern void exit(int);
#else
# include <stdio.h>
# include <stdlib.h>
#endif

typedef unsigned long long word;
typedef word Label;
#define CHECK(p) do { if (!(p)) { printf("check failed on line %d\n", __LINE__); exit(1); } } while(0)
static word pow2(unsigned e) { CHECK(e < 56); return 1ULL << e; }
static word larger(word x, word y) { return x > y ? x : y; }


typedef struct {
    Label *r;
    word size, universe;
    word leaves, merges;
} Machine;

static Label symbol(word a, unsigned d) {
    CHECK(a < (1ULL << 56) && (a & (pow2(d)-1)) == 0);
    return a | ((word)d << 56);
}
static Label get(const Machine *s, word j) {
    CHECK(j < s->size);
    return s->r[j];
}
static void copy(Machine *s, unsigned dest, unsigned src) {
    CHECK(dest<s->size);
    s->r[dest]=get(s,src);
}
static void leaf(Machine *s, unsigned dest, word a) {
    CHECK(dest<s->size && a<s->universe);
    s->r[dest]=symbol(a,0);
    ++s->leaves;
}
static void merge(Machine *s, unsigned dest, unsigned src, word a, unsigned j) {
    CHECK(a+pow2(j+1)<=s->universe && src!=dest);
    CHECK(get(s,src)==symbol(a,j));
    CHECK(get(s,dest)==symbol(a+pow2(j),j));
    s->r[dest]=symbol(a,j+1);
    ++s->merges;
}
/* Cells 0..d-1 hold the tree stack and cell d itself holds the
   right operand of every merge. The final value stays in cell d. */
static void root(Machine *s, word a, unsigned d) {
    for (word q=0; q<pow2(d); ++q) {
        leaf(s,d,a+q);
        unsigned j=0;
        while ((q >> j) & 1ULL) {
            merge(s,d,j,a+q+1-pow2(j+1),j);
            ++j;
        }
        if (j<d) copy(s,j,d);
    }
}
static void low_path(Machine *s, word n, unsigned d) {
    while (d) {
        --d;
        const word child=n>>d;
        root(s,((child&1ULL)?child-1:child+1)<<d,d);
    }
}
static void initialize(Machine *s, unsigned h, unsigned m, unsigned k) {
    if (m==1) {
        root(s,3*pow2(k),k);
        copy(s,h,k);
    }
    if (m>=2)
        for (unsigned i=0; i<m; ++i) leaf(s,h+i,0);
    low_path(s,0,h);
}

/* A tick is identified by block number r and slot q, 0 <= q < m.
   At the first level whose input has filled its bypass quota, stop.
   No clock or node tag is persisted. No division is needed. */
static void tick(Machine *s, unsigned h, unsigned m, unsigned b, word r, word q) {
    CHECK(q < m);
    word input = (r & 1ULL)*m + q;
    unsigned i=0;
    for (;;) {
        CHECK(i<m);
        const word bypass = (m-i-1)*pow2(i+1);
        if (input >= bypass) {
            input -= bypass;
            break;
        }
        input += ((r >> (i+1)) & 1ULL)*bypass;
        ++i;
    }
    const word p = input;
    CHECK(p < pow2(i+1));
    const unsigned j = b+i+1;
    const word next_block = ((r >> (i+1))+1) << (j+1);
    const word start = next_block < s->universe ? next_block+pow2(j) : 0;
    root(s,start + (p << b), b);
    unsigned u=0;
    while ((p >> u) & 1ULL) {
        CHECK(u<=i);
        merge(s,b,h+u,start+((p+1-pow2(u+1)) << b),b+u);
        ++u;
    }
    copy(s,h+(u<=i?u:i),b);
}

static void update(Machine *s, unsigned h, unsigned m, unsigned k, word n) {
    CHECK(n>0 && n<s->universe);
    const word offset=n & (pow2(k)-1);
    s->leaves=s->merges=0;
    if (m>=2 && offset>0 && offset<=m) {
        tick(s,h,m,k-1,n>>k,offset-1);
        low_path(s,n,k);
        return;
    }
    unsigned t=0;
    while (((n>>t)&1ULL)==0) ++t;
    CHECK(t<h);
    leaf(s,t,n-1);
    for (unsigned u=0; u<t; ++u) merge(s,t,u,n-pow2(u+1),u);
    for (unsigned j=k; j<t; ++j) copy(s,j,h+j-k);
    low_path(s,n,t<k?t:k);
}

/* Oracle comparison is separate from the traversal. It directly uses
   the sibling index floor(n / 2^j) XOR 1. */
static void verify(const Machine *s, word n, unsigned h) {
    for (unsigned j=0; j<h; ++j)
        CHECK(get(s,j) == symbol(((n >> j)^1ULL) << j,j));
}
static void test(unsigned h, unsigned k) {
    CHECK(1<=k && k<h && h<=26);
    const unsigned m=h-1-k;
    CHECK(m<pow2(k));
    Label registers[h+m];
    const word N=pow2(h), W=pow2(k), B=W/2;
    const word target=m<=1? W : W+B-1;
    const word fmax=m<=1? W-1+m : larger(W-1+m,W+B-2+m-k);
    Machine z={registers,h+m,N,0,0};
    initialize(&z,h,m,k);
    verify(&z,0,h);
    word peak_l=0,peak_f=0,total_l=0,total_f=0;
    for (word n=1; n<N; ++n) {
        update(&z,h,m,k,n);
        verify(&z,n,h);
        CHECK(z.leaves<=target && z.merges<=fmax);
        peak_l=larger(peak_l,z.leaves);
        peak_f=larger(peak_f,z.merges);
        total_l+=z.leaves;
        total_f+=z.merges;
    }
    CHECK(peak_l==target && peak_f==fmax);
    printf("%u,%u,%u,%u,%llu,%llu,%llu,%llu,%llu\n",
           h,k,m,h+m,N-1,peak_l,peak_f,total_l,total_f);
}
int main(void) {
    printf("H,k,m,peak_slots,updates,max_leaves,max_merges,total_leaves,total_merges\n");
    for (unsigned h=2; h<=12; ++h)
        for (unsigned k=1; k<h; ++k)
            if (h-1-k < pow2(k)) test(h,k);
    test(16,4);
    test(20,4);
    test(20,5);
    test(20,6);
    return 0;
}
