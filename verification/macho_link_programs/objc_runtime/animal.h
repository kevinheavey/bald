#include <objc/runtime.h>
@protocol Speaks
- (const char *)speak;
@end
__attribute__((objc_root_class)) @interface Animal <Speaks> { Class isa; @public int legs; }
+ (Animal *)make;
- (int)legs;
- (void)end;
@end
@interface Animal (Extra)
- (int)doubled;
@end
