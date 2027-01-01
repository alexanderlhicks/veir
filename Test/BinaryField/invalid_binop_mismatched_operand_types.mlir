// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: sed 's/add/mul/' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=MUL

// binary_field.add and binary_field.mul share this verifier. The second run renames add to mul.
// The operands have the same degree and different moduli.
// CHECK: Error verifying input program: binary_field.add: Expected operands to have the same type
// MUL: Error verifying input program: binary_field.mul: Expected operands to have the same type
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %b = "test.test"() : () -> !binary_field.elem<8, 0x1d>
  %0 = "binary_field.add"(%a, %b) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1d>) -> !binary_field.elem<8, 0x1b>
}) : () -> ()
