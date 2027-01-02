// RUN: not veir-opt %s 2>&1 | filecheck %s

// The exponent is signed.
// CHECK: binary_field.pow: expected 'exponent' to have type ui64, but got si64
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %0 = "binary_field.pow"(%a) <{"exponent" = 3 : si64}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
}) : () -> ()
