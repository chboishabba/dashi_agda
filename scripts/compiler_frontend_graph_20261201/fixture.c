unsigned char shared(unsigned char a, unsigned char b, unsigned char c) { unsigned char x = a+b; return (unsigned char)(x+x+c); }
unsigned char chain(unsigned char a, unsigned char b) { return (unsigned char)(a+b+17); }
unsigned char one(unsigned char a) { return a; }
