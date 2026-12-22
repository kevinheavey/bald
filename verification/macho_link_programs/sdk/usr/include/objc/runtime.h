#pragma once
typedef struct objc_class *Class;
typedef struct objc_object { Class isa; } *id;
typedef struct objc_selector *SEL;
#ifdef __cplusplus
extern "C" {
#endif
id class_createInstance(Class, unsigned long);
id object_dispose(id);
const char *class_getName(Class);
Class class_getSuperclass(Class);
Class objc_getClass(const char *);
const char *sel_getName(SEL);
#ifdef __cplusplus
}
#endif
