/* Arithmetic bridge. Theorems checked separately in WordFacts.lean. */
#ifdef LP_LOW_BITS
/*@ axiomatic LowBits {
    axiom offset_bound: \forall integer x; 0 <= x ==> (7 & x) == x%8;
    axiom mask_bound: \forall integer x, y; 0 <= x && 0 <= y ==> 0 <= (x&y) <= x && (x&y) <= y;
    axiom shift20: \forall integer b; 1 <= b <= 20 ==> 1 <= (1 << b) <= 1048576;
    axiom shr_nat: \forall integer x, b; 0 <= x && 0 <= b ==> 0 <= (x >> b);
    axiom half_nat: \forall integer x; 0 <= x ==> (x >> 1) == x/2;
    axiom double_nat: \forall integer x; 0 <= x ==> (x << 1) == 2*x;
    axiom even_mask: \forall integer x; 0 <= x < 4294967296 ==> (4294967294 & x) == 2*(x/2);
} */
#endif
#ifdef LP_WORD_REDUCE
/*@ axiomatic WordReduction {
    axiom div31: \forall integer x; 0 <= x ==> (x >> 31) == x/2147483648;
    axiom top_bit: \forall integer x; 0 <= x < 4294967296 ==>
        (x >> 31) == (x < 2147483648 ? 0 : 1);
    axiom full_mask: \forall integer x, y;
        0 <= x < 4294967296 && 4294967294 < y < 4294967296 ==> (x & y) == x;
    axiom neg_cast: \forall integer x; -4294967296 <= x < 0 ==> (uint32_t)x == x+4294967296;
    axiom pos_cast: \forall integer x; 4294967296 <= x < 8589934592 ==> (uint32_t)x == x-4294967296;
} */
#endif
#ifdef LP_WORD_SAMPLE
/*@ axiomatic SamplerWords {
    axiom estimate: \forall integer x,s,t;
        0 <= x < 4294967296 && 1 < s <= 1048576 && t == 4294967296/s ==>
        0 <= x*t < 18446744073709551616 && 0 <= ((x*t)>>32) < 4294967296 &&
        ((x*t)>>32)*s <= x < ((x*t)>>32)*s + 2*s;
    axiom combine20: \forall integer a,b;
        0 <= a < 1048576 && 0 <= b < 1048576 ==> 0 <= (a|b) < 1048576;
} */
#endif
#ifdef LP_BYTE_MASK
/*@ axiomatic ByteMask {
    axiom byte_mask: \forall integer x; 0 <= x < 256 ==> (255 & x) == x;
} */
#endif
