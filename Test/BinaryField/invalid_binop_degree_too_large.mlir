// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: sed 's/add/mul/' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=MUL

// binary_field.add and binary_field.mul share this verifier, which rejects a degree above
// 16777215. The second run renames add to mul.
// CHECK: Error verifying input program: binary_field.add: Expected operands to have BinaryFieldType of degree at most 16777215, but found !binary_field.elem<16777216, 0x0> instead
// MUL: Error verifying input program: binary_field.mul: Expected operands to have BinaryFieldType of degree at most 16777215, but found !binary_field.elem<16777216, 0x0> instead
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<16777216, 0x0>
  %0 = "binary_field.add"(%a, %a) : (!binary_field.elem<16777216, 0x0>, !binary_field.elem<16777216, 0x0>) -> !binary_field.elem<16777216, 0x0>
}) : () -> ()
