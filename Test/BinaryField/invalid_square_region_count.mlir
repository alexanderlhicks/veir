// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.square: Expected 0 region(s)
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %0 = "binary_field.square"(%a) ({
  }) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
}) : () -> ()
