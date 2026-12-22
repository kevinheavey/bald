#import "library.h"
@interface Loud : Greeter
@end
@implementation Loud
- (NSString *)greet:(NSString *)who { return [[super greet:who] uppercaseString]; }
- (void)dealloc { printf("loud gone\n"); }
@end
int main(void) {
    @autoreleasepool {
        NSArray<Greeter *> *all = @[[Greeter new], [Loud new]];
        all[1].mark = @"?";
        __block int count = 0;
        [all enumerateObjectsUsingBlock:^(Greeter *g, NSUInteger i, BOOL *stop) {
            count++;
            printf("%s\n", [g greet:@"w\u00f6rld"].UTF8String);
        }];
        NSDictionary *d = @{@"b": @2, @"a": @[@1.5, @YES], @"c": [NSNull null]};
        NSString *keys = [[d.allKeys sortedArrayUsingSelector:@selector(compare:)] componentsJoinedByString:@","];
        printf("%s %d %d\n", keys.UTF8String, count, [d[@"b"] intValue]);
        @try { [Greeter fail]; } @catch (NSException *e) { printf("%s\n", e.name.UTF8String); } @finally { printf("finally\n"); }
        @try { [(id)all[0] performSelector:NSSelectorFromString(@"nothing")]; } @catch (id e) { printf("unrecognized\n"); }
        dispatch_group_t group = dispatch_group_create();
        __block int done = 0;
        dispatch_group_async(group, dispatch_get_global_queue(0, 0), ^{ done = 1; });
        dispatch_group_wait(group, DISPATCH_TIME_FOREVER);
        printf("%d %s\n", done, [@"abc" reversed].UTF8String);
    }
    return 0;
}
