Each file has exactly one pointer UB; gcc -fsanitize=address,undefined reports it
(ASAN_OPTIONS=detect_stack_use_after_return=1). Expected otcc_py diagnostic keyword (default ASan mode):

| file | keyword |
|---|---|
| heap_overflow.c, heap_underflow.c | heap-buffer-overflow |
| use_after_free.c, use_after_realloc.c | use-after-free |
| double_free.c | double free |
| free_interior.c | invalid free |
| null_deref.c | null |
| misaligned.c | misaligned |
| global_overflow.c | global-buffer-overflow |
| stack_after_return.c | stack-use-after-return |
| stack_overflow.c | stack-buffer-overflow |
| literal_write.c | read-only |
| leak.c | leak |
| wild_pointer.c | wild |
