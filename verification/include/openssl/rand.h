/*@ requires n > 0 && \valid(out+(0 .. n-1));
    assigns out[0 .. n-1]; */
int RAND_priv_bytes(unsigned char *out, int n);
