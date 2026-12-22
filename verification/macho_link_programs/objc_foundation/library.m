#import "library.h"
@implementation Greeter
- (instancetype)init { if ((self = [super init])) _mark = @"!"; return self; }
- (NSString *)greet:(NSString *)who { return [NSString stringWithFormat:@"hello %@%@", who, self.mark]; }
+ (void)fail { [NSException raise:@"Failure" format:@"%d", 1]; }
@end
