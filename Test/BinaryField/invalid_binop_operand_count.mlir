// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: sed 's/add/mul/' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=MUL

// binary_field.add and binary_field.mul share this verifier. The second run renames add to mul.
// CHECK: Error verifying input program: binary_field.add: Expected 2 operand(s)
// MUL: Error verifying input program: binary_field.mul: Expected 2 operand(s)
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %0 = "binary_field.add"(%a) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
}) : () -> ()
