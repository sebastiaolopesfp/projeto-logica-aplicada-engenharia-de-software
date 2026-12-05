package controllers;
import database.DatabaseInMemory;
import models.Client;

import java.util.Optional;
import java.util.Scanner;

public class Auth {

    /*@ spec_public @*/ private DatabaseInMemory database;
    /*@ spec_public @*/ Scanner scanner = new Scanner(System.in);



    /*@
    public invariant database != null;
    public invariant scanner != null;
     @*/


    //@ public normal_behavior
    //@ requires database != null;
    //@ ensures this.database == database;


    public Auth(DatabaseInMemory database) {
        this.database = database;
    }
    /*@
@ public behavior
@ requires database != null;
@ requires scanner != null;
@ assignable database.clientLogged,
@            scanner.*,
@            System.out.outputText;
@ ensures this.database == \old(this.database);
@ ensures this.scanner == \old(this.scanner);
@*/

    public void login() {
        System.out.print("CPF: ");
        String cpf = scanner.next();
        System.out.print("Senha: ");
        String senha = scanner.next();

        Optional<Client> client = database.findUserByCpf(cpf);
        if (client == null) {
            System.out.println("Usuário não encontrado");
            return;
        }

        client.ifPresent(c -> {
            if (c.validatePassword(senha)) {
                database.setClientLogged(c);
                System.out.println("Usuário autenticado: " + c.getName());
            } else {
                System.out.println("Senha inválida");
            }
        });
    }
    /*@
    @ public normal_behavior
    @ requires database != null;
    @ assignable database.clientLogged,
    @            System.out.outputText;
    @ ensures database.getClientLogged() == null;
    @ ensures this.database == \old(this.database);
    @ ensures this.scanner == \old(this.scanner);
    @*/
    public void logout() {
        database.setClientLogged(null);
        System.out.println("Usuário deslogado");
    }
}
