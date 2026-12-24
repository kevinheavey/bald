#include <sqlite3.h>
#include <stdio.h>
static int row(void *n, int c, char **v, char **names) {
    for (int i = 0; i < c; i++) printf("%s=%s ", names[i], v[i]);
    puts("");
    return 0;
}
int main(void) {
    sqlite3 *db;
    if (sqlite3_open(":memory:", &db)) return 1;
    int code = sqlite3_exec(db, "create table t(a, b); with recursive n(i) as (select 1 union all select i+1 from n where i<500)"
        " insert into t select i, printf('%05d', i*i) from n; create index x on t(b);"
        " select count(*) c, sum(a) s, max(b) m, sqlite_version() v from t where b > '00100';", row, NULL, NULL);
    return code || sqlite3_close(db);
}
