#include"titan.h"


namespace input {

void print_array(int* arr, int size);
int* make_array(int size);
void main();


void print_array(int* arr, int size) { if (size == 0) return; else {
	ttn::trace(*arr);
	print_array(arr + 1, size - 1);
} }

int* make_array(int size) {
	int* mem = reinterpret_cast<int*>(malloc(size * sizeof(int)));
	ttn::lambda<void(int)> fill = [&](int i) {
		if (i == size) return;
		mem[i] = i;
		fill(i + 1);
	};
	fill(0);
	return mem;
}

void main() {
	int size = 10;
	int* arr = make_array(size);
	print_array(arr, size);
	free(arr);
}


}


int main() {
	input::main();
	return 0;
}
