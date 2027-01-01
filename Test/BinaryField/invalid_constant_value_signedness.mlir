// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.constant: Expected 'value' to have type i8, but found ui8 instead
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = 200 : ui8}> : () -> !binary_field.elem<8, 0x1b>
}) : () -> ()
