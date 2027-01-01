// RUN: not veir-opt %s 2>&1 | filecheck %s

// The key "\FF" is not valid UTF-8. The shared attribute printer panics on it, so the diagnostic
// must not print the attribute.
// CHECK-NOT: PANIC
// CHECK: binary_field.constant: expected 'value' to be an integer attribute{{$}}
// CHECK-NOT: PANIC
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = {"\FF" = true}}> : () -> !binary_field.elem<8, 0x1b>
}) : () -> ()
