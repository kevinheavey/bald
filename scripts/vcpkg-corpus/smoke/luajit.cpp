#if __has_include(<lua.hpp>)
#include <lua.hpp>
#else
#include <luajit/lua.hpp>
#endif
#include <stdio.h>
int main() {
    lua_State *L = luaL_newstate();
    luaL_openlibs(L);
    int code = luaL_dostring(L, "local t = {} for i = 1, 9 do t[i] = i * i end print(_VERSION, table.concat(t, ','), pcall(error, 'x'))");
    lua_close(L);
    return code;
}
