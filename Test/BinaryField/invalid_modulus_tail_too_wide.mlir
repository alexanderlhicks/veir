// RUN: not veir-opt %s 2>&1 | filecheck %s

// The parser rejects a modulus tail of 2^degree or more. Here 0x11b is the modulus
// x^8 + x^4 + x^3 + x + 1 with its leading coefficient, which the type omits. Its tail is 0x1b.
// CHECK: error: binary-field modulus tail must be below 2^8
"builtin.module"() ({
  %0 = "test.test"() : () -> !binary_field.elem<8, 0x11b>
}) : () -> ()
