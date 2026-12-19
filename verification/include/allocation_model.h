/* Fresh application storage. Extra arguments name live caller objects
 * solely to specify disjointness. Effects on the allocator's own state and
 * object retirement are outside this Typed model. */
#ifndef LP_ALLOCATION_MODEL
#define LP_ALLOCATION_MODEL

/*@ requires n == sizeof(lp_signer);
    assigns \result \from n, pk;
    ensures \result != \null ==> \valid(\result) &&
        \separated(\result,pk+(0 .. LP_PUBLIC-1)); */
lp_signer *new_signer(size_t n, uint8_t *pk);

/*@ requires n == SK;
    assigns \result \from n, k, pk;
    ensures \result != \null ==> \valid(\result+(0 .. SK-1)) &&
        \separated(\result+(0 .. SK-1),pk+(0 .. LP_PUBLIC-1)) &&
        (k != \null ==> \separated(\result+(0 .. SK-1),k)); */
uint8_t *new_raw(size_t n, lp_signer *k, uint8_t *pk);

/*@ requires n == sizeof(work);
    assigns \result \from n,k,m,s;
    ensures \result != \null ==> \valid(\result) &&
        \separated(\result,k,m+(0 .. len-1),s+(0 .. LP_SIGNATURE-1)) &&
        \base_addr(\result) != \base_addr(s) &&
        \result->prefix[64] == 0 && \result->prefix[65] == 0; */
work *new_work(size_t n, lp_signer *k, const uint8_t *m, size_t len, uint8_t *s);

/*@ requires n == sizeof(poly) && \valid(p);
    assigns *p; */
void wipe_poly(poly *p, size_t n);

typedef __typeof__(((work*)0)->trial) trial_data;
/*@ requires n == sizeof(trial_data) && \valid(t);
    assigns *t; */
void wipe_trial(trial_data *t, size_t n);

/*@ requires n == sizeof(lp_signer);
    requires k == \null || \valid(k);
    assigns \nothing; */
void retire_signer(lp_signer *k, size_t n);

/*@ requires n == sizeof(work);
    requires w == \null || \valid(w);
    assigns \nothing; */
void retire_work(work *w, size_t n);

/*@ requires n == SK;
    requires p == \null || \valid(p+(0 .. SK-1));
    assigns \nothing; */
void retire_raw(uint8_t *p, size_t n);
#endif
