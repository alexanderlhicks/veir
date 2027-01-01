// RUN: not veir-opt %s 2>&1 | filecheck %s

// The result has the degree of the operand and a different modulus.
// CHECK: Error verifying input program: binary_field.square: Expected result type to match operand type
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %0 = "binary_field.square"(%a) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1d>
}) : () -> ()
