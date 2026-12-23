/* A word-RAM witness for the traversal. C11, no run-time dependencies
   beyond the C library. Synthetic, injective labels make every read,
   merge orientation and expected node address checkable. No signing.
   Build with e.g. cc -std=c11 -O2 -Wall -Wextra -pedantic traversal.c -o traversal
   The small test driver runs all admissible cases through height 12,
   three complete height-20 traversals and a height-16 case. */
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

/* Only this oracle and the checker know the representation of values.
   The scheduler never branches on a label. The sole transient label is acc. */
typedef struct {
    Label *r;
    Label acc;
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
static void store(Machine *s, word j) {
    CHECK(j < s->size);
    s->r[j] = s->acc;
}
static void leaf(Machine *s, word a) {
    CHECK(a < s->universe);
    ++s->leaves;
    s->acc = symbol(a,0);
}
static void merge(Machine *s, word j, word a, unsigned d) {
    CHECK(a + pow2(d+1) <= s->universe);
    CHECK(get(s,j) == symbol(a,d));
    CHECK(s->acc == symbol(a+pow2(d),d));
    ++s->merges;
    s->acc = symbol(a,d+1);
}

/* Postorder tree evaluation. Only the low d slots may be overwritten.
   The low set bits of the number of consumed leaves describe the stack. */
static void root(Machine *s, word a, unsigned d) {
    for (word q=0; q<pow2(d); ++q) {
        leaf(s,a+q);
        unsigned j=0;
        while ((q >> j) & 1ULL) {
            merge(s,j,a+q+1-pow2(j+1),j);
            ++j;
        }
        if (j<d) store(s,j);
    }
}
static void low_path(Machine *s, word n, unsigned d) {
    while (d) {
        --d;
        const word child = n >> d;
        const word other = (child & 1ULL) ? child-1 : child+1;
        root(s,other << d,d);
        store(s,d);
    }
}
static void initialize(Machine *s, unsigned h, unsigned m) {
    low_path(s,0,h);
    leaf(s,0);
    for (unsigned j=0; j<m; ++j) store(s,h+j);
    CHECK(s->leaves == pow2(h));
    CHECK(s->merges == pow2(h)-1-h);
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
        merge(s,h+u,start+((p+1-pow2(u+1)) << b),b+u);
        ++u;
    }
    /* A completed target stays in the top cell of this lane. */
    store(s,h+(u<=i ? u : i));
}
static void update(Machine *s, unsigned h, unsigned m, unsigned k, word n) {
    CHECK(n>0 && n<s->universe);
    const unsigned b=k-1;
    const word offset=n & (pow2(k)-1);
    const unsigned d = offset ? b : k;
    unsigned t=0;
    while (((n >> t) & 1ULL)==0) ++t;
    CHECK(t<h);
    s->leaves=0;
    s->merges=0;
    s->acc=get(s,0); /* cold accumulator */
    if (t>=d) {
        leaf(s,n-1);
        for (unsigned u=0; u<t; ++u) merge(s,u,n-pow2(u+1),u);
        store(s,t);
        for (unsigned j=d; j<t; ++j) {
            CHECK(j>=k);
            s->acc=get(s,h+(j-k));
            store(s,j);
        }
    }
    if (offset>0 && offset<=m) tick(s,h,m,b,n >> k,offset-1);
    low_path(s,n,d);
}

/* Oracle comparison is separate from the traversal. It directly uses
   the sibling index floor(n / 2^j) XOR 1. */
static void verify(const Machine *s, word n, unsigned h) {
    for (unsigned j=0; j<h; ++j)
        CHECK(get(s,j) == symbol(((n >> j)^1ULL) << j,j));
}
static void test(unsigned h, unsigned k) {
    CHECK(1 <= k && k < h && h<=26);
    const unsigned m=h-1-k;
    CHECK(m<pow2(k));
    const word N=pow2(h);
    Label registers[h+m]; /* the exact persistent capacity */
    Machine z={registers,0,h+m,N,0,0};
    initialize(&z,h,m);
    verify(&z,0,h);
    word peak_l=0,peak_f=0,total_l=0,total_f=0,mid_l=0,mid_f=0;
    for (word n=1; n<N; ++n) {
        update(&z,h,m,k,n);
        verify(&z,n,h);
        CHECK(z.leaves <= pow2(k));
        CHECK(z.merges <= pow2(k)-1+m);
        if (n == N/2) { mid_l=z.leaves; mid_f=z.merges; }
        peak_l=larger(peak_l,z.leaves);
        peak_f=larger(peak_f,z.merges);
        total_l+=z.leaves;
        total_f+=z.merges;
    }
    CHECK(mid_l==pow2(k) && mid_f==pow2(k)-1+m);
    /* Check counts against an independent per-height formula. */
    const word W=pow2(k), B=W/2, blocks=N/W;
    const word low=(blocks-1)*(W-1) + blocks*(W-1)*(B-1);
    const word folds=blocks+(blocks-1);
    const word chunks=blocks*m;
    const word expected_l=low+folds+chunks*B;
    const word carries=chunks-(blocks-2);
    const word expected_f=low-((blocks-1)*k+blocks*(W-1)*(k-1))
        + (N/B-1)*(k-1) + ((N/B-1)-(m+2)) + chunks*(B-1)+carries;
    CHECK(expected_l==total_l && expected_f==total_f);
    printf("%u,%u,%u,%u,%u,%llu,%llu,%llu,%llu,%llu,%llu,%llu\n",
           h,k,m,h+m,h+m+1,N-1,peak_l,peak_f,mid_l,mid_f,total_l,total_f);
}
int main(void) {
    printf("H,k,m,retained,peak_slots,updates,max_leaves,max_merges,mid_leaves,mid_merges,total_leaves,total_merges\n");
    for (unsigned h=2; h<=12; ++h)
        for (unsigned k=1; k<h; ++k)
            if (h-1-k < pow2(k)) test(h,k);
    test(16,4);
    test(20,4);
    test(20,5);
    test(20,6);
    return 0;
}
