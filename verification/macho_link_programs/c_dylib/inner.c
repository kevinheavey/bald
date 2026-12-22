int shared_value = 7;
int shared_array[4] = {1, 2, 3, 4};
int inner(int x) { return x + shared_value; }
int own_address(int (*f)(int)) { return f == inner; }
