// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: sed 's/add/mul/' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=MUL

// binary_field.add and binary_field.mul share this verifier. The second run renames add to mul.
// CHECK: Error verifying input program: binary_field.add: Expected operands to have BinaryFieldType of positive degree, but found !binary_field.elem<0, 0x0> instead
// MUL: Error verifying input program: binary_field.mul: Expected operands to have BinaryFieldType of positive degree, but found !binary_field.elem<0, 0x0> instead
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<0, 0x0>
  %0 = "binary_field.add"(%a, %a) : (!binary_field.elem<0, 0x0>, !binary_field.elem<0, 0x0>) -> !binary_field.elem<0, 0x0>
}) : () -> ()
