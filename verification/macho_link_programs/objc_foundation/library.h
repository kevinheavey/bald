#import <Foundation/Foundation.h>
@interface Greeter : NSObject
@property (copy) NSString *mark;
- (NSString *)greet:(NSString *)who;
+ (void)fail;
@end
@interface NSString (Reversed)
- (NSString *)reversed;
@end
