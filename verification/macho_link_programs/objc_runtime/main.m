#include <stdio.h>
#include "animal.h"
@interface Bird : Animal { int wings; }
@end
static int loaded;
@implementation Bird
+ (void)load { loaded = 1; }
+ (Animal *)make { Bird *b = (Bird *)[super make]; b->legs = 2; b->wings = 2; return b; }
- (const char *)speak { return "tweet"; }
- (int)legs { return [super legs] + wings; }
@end
int main(void) {
    Animal *all[] = {[Animal make], [Bird make]};
    for (int i = 0; i < 2; i++) {
        printf("%s %d %d\n", [all[i] speak], [all[i] legs], [all[i] doubled]);
        [all[i] end];
    }
    printf("%d %s %s\n", loaded, class_getName(class_getSuperclass(objc_getClass("Bird"))), sel_getName(@selector(doubled)));
    return 0;
}
