unsigned transfer(unsigned a, unsigned b) { while(a) { --a; ++b; } return b; }
unsigned double_it(unsigned a) { unsigned b=0; while(a) { --a; b+=2; } return b; }
