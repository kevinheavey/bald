#include "animal.h"
/* Only -ObjC loads an archive member for its category. */
@implementation Animal (Extra)
- (int)doubled { return legs * 2; }
@end
