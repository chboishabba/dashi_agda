#include <stdio.h>
unsigned char shared(unsigned char,unsigned char,unsigned char);
unsigned char chain(unsigned char,unsigned char);
int main(void){
    for(unsigned x=0;x<256;x++)for(unsigned y=0;y<256;y++){
        if(putchar(shared(x,y,x^y))==EOF||putchar(chain(x,y))==EOF)return 1;
    }
    return 0;
}
