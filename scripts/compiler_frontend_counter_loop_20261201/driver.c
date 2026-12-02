#include <stdio.h>
#include <stdlib.h>
#include <string.h>
unsigned transfer(unsigned,unsigned); unsigned double_it(unsigned);
int main(int c,char **v){unsigned a=strtoul(v[2],0,10),b=strtoul(v[3],0,10);printf("%u\n",strcmp(v[1],"transfer")==0?transfer(a,b):double_it(a));}
