// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.add: Expected operands to have BinaryFieldType of positive degree, but found !binary_field.elem<0, 0x0> instead
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<0, 0x0>
  %0 = "binary_field.add"(%a, %a) : (!binary_field.elem<0, 0x0>, !binary_field.elem<0, 0x0>) -> !binary_field.elem<0, 0x0>
}) : () -> ()
