// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: binary_field.pow: expected only 'exponent' property, but got 2 properties
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %0 = "binary_field.pow"(%a) <{"exponent" = 3 : ui64, "unexpected" = true}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
}) : () -> ()
