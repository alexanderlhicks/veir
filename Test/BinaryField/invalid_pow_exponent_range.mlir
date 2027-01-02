// RUN: not veir-opt %s 2>&1 | filecheck %s

// The exponent 2^64 does not fit in 64 bits.
// CHECK: integer constant out of range for attribute
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %0 = "binary_field.pow"(%a) <{"exponent" = 18446744073709551616 : ui64}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
}) : () -> ()
