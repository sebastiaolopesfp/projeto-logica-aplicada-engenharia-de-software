package controllers;
import models.Client;
import database.DatabaseInMemory;
import java.util.Scanner;

public class ClientController {
    /*@ spec_public @*/ private DatabaseInMemory database;
    /*@ spec_public @*/ Scanner scanner = new Scanner(System.in);

    //@ public normal_behavior
//@ requires database != null;
//@ ensures this.database == database;
    public ClientController(DatabaseInMemory database) {
        this.database = database;
    }


    //@ public normal_behavior
    //@ requires database != null;
    //@ requires scanner != null;
    //@ assignable database.clients.*, System.out.outputText;
    //@ ensures database.clients.size() ==
    //@         \old(database.clients.size()) + 1;
    //@ ensures database.clients.get(
    //@         database.clients.size() - 1) != null;






    public void createClient() {
        System.out.print("Nome: ");
        String name = scanner.next();
        System.out.print("CPF: ");
        String cpf = scanner.next();
        System.out.print("Senha: ");
        String password = scanner.next();
        Client client = Client.createClient(name, cpf, password);
        database.addClient(client);
    }


}
