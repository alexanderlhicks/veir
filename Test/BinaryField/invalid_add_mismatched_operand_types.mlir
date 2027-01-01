// RUN: not veir-opt %s 2>&1 | filecheck %s

// The operands have the same degree and different moduli.
// CHECK: Error verifying input program: binary_field.add: Expected operands to have the same type
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<8, 0x1b>
  %b = "test.test"() : () -> !binary_field.elem<8, 0x1d>
  %0 = "binary_field.add"(%a, %b) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1d>) -> !binary_field.elem<8, 0x1b>
}) : () -> ()
