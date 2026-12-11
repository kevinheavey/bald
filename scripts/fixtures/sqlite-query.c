#include "sqlite3.h"
#include <stdio.h>
#include <stdlib.h>
static void exec(sqlite3 *db,const char *sql){
  char *error=0;
  if(sqlite3_exec(db,sql,0,0,&error)!=SQLITE_OK){fprintf(stderr,"%s\n",error);exit(1);}
}
int main(void){
  sqlite3 *db=0;sqlite3_stmt *stmt=0;
  if(sqlite3_open(":memory:",&db)!=SQLITE_OK)return 1;
  exec(db,"BEGIN; CREATE TABLE values_table(k INTEGER PRIMARY KEY, v TEXT);"
          "WITH RECURSIVE n(x) AS (VALUES(1) UNION ALL SELECT x+1 FROM n WHERE x<10000) "
          "INSERT INTO values_table SELECT x,printf('value-%d',x) FROM n; COMMIT;");
  exec(db,"CREATE INDEX text_index ON values_table(v); BEGIN; DELETE FROM values_table; ROLLBACK;");
  const char *sql="SELECT count(*),sum(k),json_extract('{\"answer\":42}','$.answer') FROM values_table";
  if(sqlite3_prepare_v2(db,sql,-1,&stmt,0)!=SQLITE_OK)return 2;
  if(sqlite3_step(stmt)!=SQLITE_ROW || sqlite3_column_int(stmt,0)!=10000 ||
     sqlite3_column_int64(stmt,1)!=50005000 || sqlite3_column_int(stmt,2)!=42)return 3;
  sqlite3_finalize(stmt);sqlite3_close(db);puts("sqlite=ok");return 0;
}
