#include "animal.h"
@implementation Animal
+ (void)initialize {}
+ (Animal *)make { Animal *a = class_createInstance((Class)self, 0); a->legs = 4; return a; }
- (const char *)speak { return "..."; }
- (int)legs { return legs; }
- (void)end { object_dispose((id)self); }
@end
