#import "library.h"
@implementation NSString (Reversed)
- (NSString *)reversed {
    NSMutableString *s = [NSMutableString new];
    for (NSInteger i = (NSInteger)self.length - 1; i >= 0; i--) [s appendFormat:@"%C", [self characterAtIndex:i]];
    return s;
}
@end
